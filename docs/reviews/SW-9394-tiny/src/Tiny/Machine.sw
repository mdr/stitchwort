-- The stack machine and the compiler to it.
namespace Tiny
import Std (Array, Bool, List, Map, Nat, Result, Text)

-- A jump counts from the instruction after it, `Jump 0` being no jump at all;
-- `JumpBack n` goes to the `n`th instruction before itself.
type Instr =
  | Push (value: Value)
  | Load (name: Text)
  | Store (name: Text)
  | Operate (op: Op)
  | Flip
  | Jump (over: Nat)
  | JumpBack (back: Nat)
  | JumpIfFalse (over: Nat)
  | Write

def Expr.compile: Expr → List Instr
  | Lit v => [Push v]
  | Var name => [Load name]
  | Bin op l r => l.compile ++ (r.compile ++ [Operate op])
  | Not inner => inner.compile ++ [Flip]
  | AndAlso l r =>
    let right := r.compile
    l.compile ++ [JumpIfFalse (right.length + 1), ..right ++ [Jump 1, Push (Truth False)]]
  | OrElse l r => l.compile ++ [JumpIfFalse 2, Push (Truth True), Jump r.compile.length, ..r.compile]

def Stmt.compile (stmt: Stmt): List Instr := match stmt with
  | Assign name value => value.compile ++ [Store name]
  | Print value => value.compile ++ [Write]
  | If condition yes no =>
    let yesCode := Stmt.compileAll yes
    let noCode := Stmt.compileAll no
    condition.compile ++ [JumpIfFalse (yesCode.length + 1), ..yesCode ++ [Jump noCode.length, ..noCode]]
  | While condition body =>
    let check := condition.compile
    let code := Stmt.compileAll body
    check ++ [JumpIfFalse (code.length + 1), ..code ++ [JumpBack (check.length + 1 + code.length)]]

def Stmt.compileAll (stmts: List Stmt): List Instr := match stmts with
  | [] => []
  | [first, ..rest] => Stmt.compile first ++ Stmt.compileAll rest

type Machine = { at: Nat, stack: List Value, vars: Vars, printed: List Value }

-- `Broken` is for code that no compiler here writes: an operator with too few
-- values on the stack.
type Crash = | Error (error: RunError) | Broken

type Step = | Running (machine: Machine) | Ended | Crashed (crash: Crash)

def Machine.next (machine: Machine) (stack: List Value): Step := Running { machine | at = machine.at + 1, stack }

def Machine.obey (machine: Machine) (instr: Instr): Step := match instr, machine.stack with
  | Push v, stack => machine.next [v, ..stack]
  | Load name, stack =>
    match machine.vars.get name with
      | Some v => machine.next [v, ..stack]
      | None => Crashed (Error (Unset name))
  | Store name, [v, ..stack] => Running { machine | at = machine.at + 1, stack, vars = machine.vars.insert name v }
  | Operate op, [b, a, ..stack] =>
    match op.apply a b with
      | Ok v => machine.next [v, ..stack]
      | Err e => Crashed (Error e)
  | Flip, [a, ..stack] =>
    match a.flip with
      | Ok v => machine.next [v, ..stack]
      | Err e => Crashed (Error e)
  | Jump over, _ => Running { machine | at = machine.at + 1 + over }
  | JumpBack back, _ => Running { machine | at = machine.at - back }
  | JumpIfFalse over, [Truth False, ..stack] => Running { machine | at = machine.at + 1 + over, stack }
  | JumpIfFalse _, [Truth True, ..stack] => machine.next stack
  | JumpIfFalse _, [Number n, .._] => Crashed (Error (WrongKind Truths (Number n)))
  | Write, [v, ..stack] => Running { machine | at = machine.at + 1, stack, printed = [v, ..machine.printed] }
  | _, _ => Crashed Broken

def Machine.step (machine: Machine) (code: Array Instr): Step := match code.get machine.at with
  | None => Ended
  | Some instr => machine.obey instr

type Halt =
  | Completed (machine: Machine)
  | Failed (crash: Crash) (printed: List Value)
  | OutOfSteps (printed: List Value)

def Machine.run (machine: Machine) (code: Array Instr) (steps: Nat): Halt := match steps with
  | Zero => OutOfSteps machine.printed
  | Succ fewer =>
    match machine.step code with
      | Running next => next.run code fewer
      | Ended => Completed machine
      | Crashed crash => Failed crash machine.printed

def Machine.start: Machine := { at = 0, stack = [], vars = Map.empty, printed = [] }
