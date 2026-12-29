-- expect-error: E-AUTO-STUCK
-- `==` on `Tags` compares their items, so the test computes to the lists' decision. The error shows it as the lists' `==`, not as the insides of the decision (SW-8948).
import Std (byDecision, DecEq)

type Tags = { items: List Nat, small: items.length ≤ 9 }

instance Tags.instDecEq: DecEq Tags := DecEq.byKey (.items) Tags.ext

theorem same ∀ (y: Tags): (y == y) = True := byDecision
