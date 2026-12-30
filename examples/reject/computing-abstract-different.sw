-- expect-error: E-REFL
-- expect-error: E-AUTO-FALSE
-- Bags that aren't equal stay so when their type's equality is asked
-- (SW-5569).
import Std (Bag, Nat, byDecision)

theorem computed: [1, 2].toBag = [2, 2].toBag := byComputing

theorem decided: [1, 2].toBag = [2, 2].toBag := byDecision
