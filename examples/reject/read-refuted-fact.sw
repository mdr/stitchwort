-- expect-error: E-UNKNOWN-FIELD
-- `¬((a == b) = True)` takes a test fact, which a proof of `a = b` builds:
-- there is nothing to `.read` (SW-9343).
import Std (Nat)

theorem refuted ∀ (a b: Nat) (same: a = b) (fact: ¬((a == b) = True)): Void := fact.read same

-- What the note says to write.
theorem applied ∀ (a b: Nat) (same: a = b) (fact: ¬((a == b) = True)): Void := fact same
