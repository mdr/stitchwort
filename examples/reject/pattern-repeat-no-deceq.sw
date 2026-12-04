-- expect-error: E-INSTANCE-NONE
-- A repeat compares the two parts with `DecEq`, so at a type without one
-- (here functions) it is the missing instance, worded about the repeat
-- since no `=` is written (docs/proposals/equality-patterns.md §2.4).
import Std (Bool, Nat)

type Pair = | MkPair (f: Nat → Nat) (n: Nat)

def sameFunction: Pair → Pair → Bool
  | MkPair f _, MkPair f _ => True
  | _, _ => False
