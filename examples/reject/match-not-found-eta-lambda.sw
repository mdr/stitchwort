-- expect-error: E-REFL
-- SW-2773: the note about a lambda is given when a lambda in the goal calls
-- the function being searched for, as `n => combine n 3` does: `combine 3`
-- is not found in it, since the lambda holds a different call. A goal whose
-- lambdas never mention that function (the predicate of an `∃`) doesn't get
-- the note (as-written-unconfirmed-other-rounds).
import Std (List, Nat)

opaque def combine (a b: Nat): Nat := a + b

theorem viaLambda ∀ (xs: List Nat): xs.map (n => combine n 3) = xs := match found: combine 3 with | g => byComputing
