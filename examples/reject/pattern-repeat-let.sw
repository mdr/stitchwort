-- expect-error: E-PATTERN-REPEAT
-- A `let` pattern can't fail, so a name written twice in it can't compare
-- the parts: the second `a` would only hide the first.
import Std (Nat)

def first (p: (Nat, Nat)): Nat :=
  let (a, a) := p
  a
