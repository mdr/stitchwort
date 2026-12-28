-- expect-error: E-AUTO-STUCK
-- `==` on `Tags` compares their items, so the test computes to the lists'
-- decision. The error shows the test as it is written, `y == y`.
import Std (byDecision, DecEq)

type Tags = { items: List Nat, small: items.length ≤ 9 }

instance Tags.instDecEq: DecEq Tags := DecEq.byKey (.items) Tags.ext

theorem same ∀ (y: Tags): (y == y) = True := byDecision
