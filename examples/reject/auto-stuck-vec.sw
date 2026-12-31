-- expect-error: E-AUTO-STUCK
-- Vectors are equal when their lists are, so the test computes to the lists' decision inside an `if`. The note shows it as the lists' `==`, not as the insides of the decision (SW-9158).
import Std (byDecision, Vec)

theorem same ∀ (y: Vec Nat 2): (y == y) = True := byDecision
