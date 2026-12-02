-- `collapse.induct`, for a lifted `match` on a recursive call whose guarded
-- alternative is followed by a catch-all. The catch-all's case takes the
-- hypothesis its equation does: wherever the guarded alternative's pattern
-- matches, its condition is false (`notAlt1: ∀ y more => collapse rest =
-- [y, ..more] → (x == y) = False`). The principle's proof splits the
-- condition where the pattern matches and proves `notAlt1` from its
-- failure (SW-5492).
import Std (Bool, Eq, List, Nat)

def collapse: List Nat → List Nat
  | [] => []
  | [x, ..rest] =>
    match collapse rest with
      | [y, ..more] if x == y => more
      | kept => [x, ..kept]

theorem collapseLe ∀ (xs: List Nat): (collapse xs).length ≤ xs.length := match induct (collapse xs) with
  | eq1 => byComputing
  | eq2Cons x rest y more isCons guard ih => rewrite isCons at ih then arithmetic
  | eq2Alt2 x rest notAlt1 ih => ih

-- No two neighbours of the result are equal.
def reduced: List Nat → Bool
  | [a, b, ..rest] => !(a == b) && reduced [b, ..rest]
  | _ => True

theorem reducedTail ∀ (y: Nat) (more: List Nat): reduced [y, ..more] = True → reduced more = True := h =>
  match more with
    | [] => byComputing
    | [b, ..rest] => (Bool.andElim _ _ h).right

theorem collapseReduced ∀ (xs: List Nat): reduced (collapse xs) = True := match induct (collapse xs) with
  | eq1 => byComputing
  | eq2Cons x rest y more isCons guard ih => reducedTail y more (rewrite isCons at ih)
  | eq2Alt2 x rest notAlt1 ih =>
    match hs: collapse rest with
      | [] => byComputing
      | [y, ..more] => rewrite notAlt1 y more byComputing then ih
