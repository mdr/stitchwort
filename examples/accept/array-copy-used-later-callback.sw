-- expect-warning: W-ARRAY-COPY
-- An array a callback's result built, changed where it is used again
-- afterwards, reports the later use, not the callback: whatever the
-- callback does, the change copies (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

def foldKept (change: Array Nat → Nat → Array Nat) (xs: Array Nat): Nat :=
  let a := xs.foldLeft Array.empty (acc => x => change acc x)
  (a.push 1).size + a.size
