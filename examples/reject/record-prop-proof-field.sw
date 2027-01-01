-- A proof field of a proposition is no data, but its type names the data beside
-- it, which can't be taken out. The error says so, and the pattern that gets the
-- field out (SW-9359).
-- expect-error: E-PROP-ELIM
import Std (Nat)

type Cut (all: Nat): Prop = { part: Nat, small: part ≤ all }

theorem someFits ∀ (all: Nat) (cut: Cut all): ∃ (part: Nat) => part ≤ all :=
  let small := cut.small
  (_, small)

-- The pattern it writes.
theorem someFitsToo ∀ (all: Nat) (cut: Cut all): ∃ (part: Nat) => part ≤ all :=
  let { small, .. } := cut
  (_, small)
