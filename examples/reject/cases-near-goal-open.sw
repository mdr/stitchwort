-- expect-error: E-CASES-BUDGET
-- What `cases` split is named, and so is the test of the goal that is left once
-- what the goal waits for is split: the facts about `a` to `g` are beside the
-- point. (SW-9357) No values are tried for a `p` that can be anything, so the
-- first case left open doesn't end it (SW-9370).
import Std (Nat, Option)

def kept (late: Bool) (n: Nat): Option Nat := if late then None else Some n

def choose (left: Bool) (x y: Nat): Nat := if left then x else y

theorem keptMore
    (p: Prop)
    (isP: p)
    (n found: Nat)
    (late early a b c d e f g: Bool)
    (x y: Nat)
    (isKept: kept late n = Some found)
    (isA: choose a x y = 5)
    (isB: choose b x y = 5)
    (isC: choose c x y = 5)
    (isD: choose d x y = 5)
    (isE: choose e x y = 5)
    (isF: choose f x y = 5)
    (isG: choose g x y = 5):
    choose early n (n + 1) = found :=
  cases
