-- expect-error: E-MATCH-MOTIVE
-- A proof left out of the call that can't be found (SW-9095).
import Std (Eq, List, Nat)

def get: (xs: List a) → (i: Nat) → [auto ok: i < xs.length] → a
  | [x, ..rest], 0 => x
  | [x, ..rest], Succ i => get rest i

theorem itself ∀ (xs: List a) (i: Nat): i = i := match induct (get xs i) with
  | eq1 _ x rest => byComputing
  | eq2 x rest i ok ih => byComputing
