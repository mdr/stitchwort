-- Only a lambda a clause lambda could write fires the clause-lambda lints.
-- None fires here: a parameter used beside its `match`, or one with a
-- written type, has no clause lambda; an `@[allow]` silences one; and a
-- clause lambda is already one.
import Std (List, Nat)

type Op = | Add | Multiply

def again (operators: List Op): List Op := operators.map (op =>
  match op with
    | Add => op
    | Multiply => Add)

def typed (operators: List Op): List Nat := operators.map ((op: Op) =>
  match op with
    | Add => 1
    | Multiply => 2)

@[allow "match-lambda"]
def allowed (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def clause (operators: List Op): List Nat :=
  operators.map (match
    | Add => 1
    | Multiply => 2)
