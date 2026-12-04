-- expect-error: E-PATTERN-REPEAT
-- Each binder of a `match induct` case names a different part of the case, so
-- a name written twice would hide the first.
import Std (List, Nat)

def repeats: List Nat → Nat
  | [a, b, ..rest] if a = b => 1 + repeats [b, ..rest]
  | [_, ..rest] => repeats rest
  | [] => 0

theorem atMost ∀ (xs: List Nat): repeats xs ≤ xs.length :=
  match induct (repeats xs) with
    | eq1 a a rest same below => ?
    | eq2 x rest notArm1 below => ?
    | eq3 => ?
