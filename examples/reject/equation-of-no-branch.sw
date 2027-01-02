-- expect-error: E-UNKNOWN-NAME
-- One `.ifFalse` too few, one too many, and a word that is no branch's: the error
-- lists the equations of the arm (SW-9430).
import Std (Nat)

def grade (marks: Nat): Nat := match marks with
  | Zero => 0
  | Succ k =>
    if k < 5 then 1
    else if k < 9 then 2
    else 3

theorem tooFew ∀ (k: Nat) (h: ¬(k < 5)) (less: k < 9): grade (Succ k) = 2 := grade.eq2.ifFalse k h less

theorem tooMany ∀ (k: Nat) (h: k < 5): grade (Succ k) = 1 := grade.eq2.ifTrue.ifTrue k h

theorem noBranch ∀ (k: Nat) (h: k < 5): grade (Succ k) = 1 := rewrite grade.eq2.ifYes k h
