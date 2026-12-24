-- expect-error: E-CASES

-- Only the goal says what `holds` is, so the call is tried with the goal
-- first, and then without, where the first function's parameters have no
-- type yet. The error is the first try's, in the second function.

import Std (Nat)

type Keeps (holds: Nat → Prop): Prop =
  | Kept (all: ∀ (n: Nat) => holds n)

theorem keeps ∀ (holds: Nat → Prop) (small: ∀ (n: Nat) (made: n < 5) => holds n)
    (large: ∀ (n: Nat) (made: 5 <= n) => holds n):
    Keeps holds :=
  Keeps.Kept (n => if under: n < 5 then small n under else large n arithmetic)

theorem never ∀ (f: Nat → Bool): Keeps (n => n < 5 ∨ f n = True) :=
  keeps _ (n made => arithmetic) (n made => cases)
