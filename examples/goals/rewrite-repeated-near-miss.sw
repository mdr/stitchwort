-- A `rewrite` confirms its result cheaply where the goal computes to the
-- same near miss many times over: `copies xs j` computes to 2^15 copies of
-- `xs.getOr j 0`, which is not the rule's `(xs.map double).getOr j 0` but
-- takes computing to tell apart. The check for copies of the left side
-- hidden in calls compares that candidate once, not 2^15 times, so it
-- doesn't run out of its budget, and there is no W-REWRITE-UNCONFIRMED
-- (SW-5997).
import Std (List, Nat)

def double (x: Nat): Nat := x + x

def copies (xs: List Nat) (j: Nat): Nat :=
  let x0 := xs.getOr j 0
  let x1 := x0 + x0
  let x2 := x1 + x1
  let x3 := x2 + x2
  let x4 := x3 + x3
  let x5 := x4 + x4
  let x6 := x5 + x5
  let x7 := x6 + x6
  let x8 := x7 + x7
  let x9 := x8 + x8
  let x10 := x9 + x9
  let x11 := x10 + x10
  let x12 := x11 + x11
  let x13 := x12 + x12
  let x14 := x13 + x13
  let x15 := x14 + x14
  x15

theorem confirmed ∀ (xs: List Nat) (j b r: Nat)
    (picked: (xs.map double).getOr j 0 = b):
    (xs.map double).getOr j 0 + copies xs j = r :=
  rewrite picked then ?
