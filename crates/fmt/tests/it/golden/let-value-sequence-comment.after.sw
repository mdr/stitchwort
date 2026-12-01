import Std (Nat)

def f (p: Nat): Nat :=
  let (a, b) :=
    (1, 2); (3, 4)
  -- a comment between the value and the body
  a + p
