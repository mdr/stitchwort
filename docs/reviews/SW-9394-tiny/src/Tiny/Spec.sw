-- What is proved about Tiny. Each `Prop` here is a claim; the theorem of the
-- same name in `Tiny.Proofs` proves it.
namespace Tiny.Spec
import Std (Fail, List, Result, Text)
import Tiny (..)

--| Every variable the checker is sure of has a value, of the kind it found.
def Fits (vars: Vars) (kinds: Kinds): Prop :=
  ∀ (name: Text) (kind: Kind) => kinds.get name = Some { kind, sure = True }
    → (∃ (value: Value) => vars.get name = Some value ∧ value.kind = kind)

--| What a run without a wrong kind may give: a value of this kind, or a
--| division by zero.
def Sound (result: Result Value RunError) (kind: Kind): Prop := match result with
  | Ok value => value.kind = kind
  | Err error => error = DividedByZero

--| (c) An expression that the checker accepts gives a value of the kind it
--| found, or divides by zero: no wrong kind, and no variable without a value.
def CheckedNeverGoesWrong: Prop :=
  ∀ (expr: Expr) (kinds: Kinds) (vars: Vars) (kind: Kind) => expr.kind kinds = Ok kind
    → Fits vars kinds
    → Sound (expr.eval vars) kind

--| (a) The optimiser keeps the meaning of every expression that the checker
--| accepts, its value or its error. (It is false of others: `x + 0` becomes
--| `x`, and where `x` is a boolean the first is an error.)
def OptimiserKeepsMeaning: Prop :=
  ∀ (expr: Expr) (kinds: Kinds) (vars: Vars) (kind: Kind) => expr.kind kinds = Ok kind
    → Fits vars kinds
    → expr.optimise.eval vars = expr.eval vars

def Machine.before (stack: List Value) (vars: Vars) (printed: List Value): Machine := { at = 0, stack, vars, printed }

--| (b) The code of an expression, run on any stack, ends with the expression's
--| value on top of that stack and nothing else changed, or fails with the
--| expression's error.
def CompiledExpressionGivesItsValue: Prop := ∀ (expr: Expr) (stack: List Value) (vars: Vars) (printed: List Value) =>
  let code := expr.compile
  let start := Machine.before stack vars printed
  match expr.eval vars with
    | Ok value =>
      ∃ (steps: Nat) => start.run code.toArray steps = Completed { start | at = code.length, stack = [value, ..stack] }
    | Err error => ∃ (steps: Nat) => start.run code.toArray steps = Failed (Error error) printed

--| (e) The code of a whole program does what the program does, loops included:
--| it ends with the same variables, the same things printed and an empty
--| stack, or fails with the same error after printing the same. Nothing is
--| said of a run of the program that was given too few turns.
def CompiledProgramDoesTheSame: Prop := ∀ (program: Program) (turns: Nat) =>
  let code := Stmt.compileAll program
  match Stmt.runAll program turns State.start with
    | Finished { vars, printed } =>
      ∃ (steps: Nat) => Machine.start.run code.toArray steps = Completed { at = code.length, stack = [], vars, printed }
    | Stopped error printed =>
      error ≠ TooManyTurns → (∃ (steps: Nat) => Machine.start.run code.toArray steps = Failed (Error error) printed)

--| A text a variable can have: letters, digits and `_`, not starting with a
--| digit, and not a reserved word.
def isName (text: Text): Bool := isWord text && text ∉ reserved

def isWord (text: Text): Bool := match text.toList with
  | [first, ..rest] => isNameStart first && rest.all isNamePart
  | [] => False

--| Every variable of the expression has a name that can be written.
def Expr.named: Expr → Bool
  | Lit _ => True
  | Var name => isName name
  | Not e => e.named
  | Bin _ l r | AndAlso l r | OrElse l r => l.named && r.named

--| (d) The text an expression is printed as is read back as that expression.
def PrintedExpressionIsReadBack: Prop :=
  ∀ (expr: Expr) => expr.named = True → Fail.toResult (() => Expr.parse expr.text) = Ok expr

--| (c) for programs: one that the checker accepts stops early only for a
--| division by zero, or for want of turns.
def CheckedProgramNeverGoesWrong: Prop :=
  ∀ (program: Program) (kinds: Kinds) (turns: Nat) (error: RunError) (printed: List Value) => program.check = Ok kinds
    → Stmt.runAll program turns State.start = Stopped error printed
    → error = DividedByZero ∨ error = TooManyTurns

--| (a) for programs: the optimiser keeps what a program that the checker
--| accepts does: its variables, what it prints and its error.
def OptimiserKeepsPrograms: Prop :=
  ∀ (program: Program) (kinds: Kinds) (turns: Nat) => program.check = Ok kinds
    → Stmt.runAll (Stmt.optimiseAll program) turns State.start = Stmt.runAll program turns State.start
