-- What programs mean.
namespace Tiny
import Std (Bool, Int, List, Map, Nat, Result, Text)

type Kind = | Numbers | Truths

def Kind.text: Kind → Text
  | Numbers => "a number"
  | Truths => "a boolean"

def Value.kind: Value → Kind
  | Number _ => Numbers
  | Truth _ => Truths

type RunError =
  | DividedByZero
  | WrongKind (wanted: Kind) (found: Value)
  | Unset (name: Text)
  | TooManyTurns

def RunError.text: RunError → Text
  | DividedByZero => "division by zero"
  | WrongKind wanted found => "expected ${wanted.text}, got ${found.text}"
  | Unset name => "the variable ${name} has no value yet"
  | TooManyTurns => "a loop went round too many times"

def Op.onNumbers (op: Op) (a b: Int): Result Value RunError := match op with
  | Plus => Ok (Number (a + b))
  | Minus => Ok (Number (a - b))
  | Times => Ok (Number (a * b))
  | Over => if b == 0 then Err DividedByZero else Ok (Number (a / b))
  | Rest => if b == 0 then Err DividedByZero else Ok (Number (a % b))
  | Below => Ok (Truth (a < b))
  | AtMost => Ok (Truth (a <= b))
  | Same => Ok (Truth (a == b))

def Op.apply (op: Op) (a b: Value): Result Value RunError := match a, b with
  | Number x, Number y => op.onNumbers x y
  | Number _, Truth y => Err (WrongKind Numbers (Truth y))
  | Truth x, _ => Err (WrongKind Numbers (Truth x))

def Value.flip: Value → Result Value RunError
  | Truth b => Ok (Truth (not b))
  | Number n => Err (WrongKind Truths (Number n))

type Vars = Map Text Value

def Expr.eval (expr: Expr) (vars: Vars): Result Value RunError := match expr with
  | Lit v => Ok v
  | Var name =>
    match vars.get name with
      | Some v => Ok v
      | None => Err (Unset name)
  | Bin op l r =>
    match l.eval vars with
      | Err e => Err e
      | Ok a =>
        match r.eval vars with
          | Err e => Err e
          | Ok b => op.apply a b
  | Not inner =>
    match inner.eval vars with
      | Err e => Err e
      | Ok a => a.flip
  | AndAlso l r =>
    match l.eval vars with
      | Err e => Err e
      | Ok (Truth True) => r.eval vars
      | Ok (Truth False) => Ok (Truth False)
      | Ok (Number n) => Err (WrongKind Truths (Number n))
  | OrElse l r =>
    match l.eval vars with
      | Err e => Err e
      | Ok (Truth True) => Ok (Truth True)
      | Ok (Truth False) => r.eval vars
      | Ok (Number n) => Err (WrongKind Truths (Number n))

-- `printed` has the newest value first.
type State = { vars: Vars, printed: List Value }

def State.start: State := { vars = Map.empty, printed = [] }

type Outcome =
  | Finished (state: State)
  | Stopped (error: RunError) (printed: List Value)

-- A program may loop for ever, and the theorems are about programs that may,
-- so a run takes a bound, `turns`: a loop may go round that many times (and one
-- inside it as many times less the turns already taken). Running out is a
-- result of its own, `TooManyTurns`, never an answer.
def Stmt.run (stmt: Stmt) (turns: Nat) (state: State): Outcome := match stmt with
  | Assign name value =>
    match value.eval state.vars with
      | Err e => Stopped e state.printed
      | Ok v => Finished { state | vars = state.vars.insert name v }
  | Print value =>
    match value.eval state.vars with
      | Err e => Stopped e state.printed
      | Ok v => Finished { state | printed = [v, ..state.printed] }
  | If condition yes no =>
    match condition.eval state.vars with
      | Err e => Stopped e state.printed
      | Ok (Truth True) => Stmt.runAll yes turns state
      | Ok (Truth False) => Stmt.runAll no turns state
      | Ok (Number n) => Stopped (WrongKind Truths (Number n)) state.printed
  | While condition body =>
    match condition.eval state.vars with
      | Err e => Stopped e state.printed
      | Ok (Truth False) => Finished state
      | Ok (Number n) => Stopped (WrongKind Truths (Number n)) state.printed
      | Ok (Truth True) =>
        match turns with
          | Zero => Stopped TooManyTurns state.printed
          | Succ fewer =>
            match Stmt.runAll body fewer state with
              | Stopped e printed => Stopped e printed
              | Finished next => (While condition body).run fewer next

def Stmt.runAll (stmts: List Stmt) (turns: Nat) (state: State): Outcome := match stmts with
  | [] => Finished state
  | [first, ..rest] =>
    match first.run turns state with
      | Stopped e printed => Stopped e printed
      | Finished next => Stmt.runAll rest turns next
