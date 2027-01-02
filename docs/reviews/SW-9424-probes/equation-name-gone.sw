import Std (Nat, Option)

def grade (marks: List Nat): Option Nat := match marks with
  | [n] =>
    if n < 3 then None
    else if n < 5 then Some 0
    else Some 1
  | _ => None

-- One `.ifFalse` too few, as after an `if` is added to `grade`.
theorem top ∀ (n: Nat) (h: 5 ≤ n): grade [n] = Some 1 := grade.eq1.ifFalse n arithmetic

-- One too many.
theorem more ∀ (n: Nat) (h: 5 ≤ n): grade [n] = Some 1 := grade.eq1.ifFalse.ifFalse.ifFalse n arithmetic arithmetic
