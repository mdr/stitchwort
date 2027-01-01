-- One `.read` before an argument reads on to a function: `(a != b) = True`
-- reads as `(a == b) = False`, which takes no argument, and that as `a ≠ b`
-- (SW-9343).
import Std (Nat)

theorem differs ∀ (a b: Nat) (same: a = b) (fact: (a != b) = True): Void := fact.read same

theorem differsNot ∀ (a b: Nat) (same: a = b): (a != b) = False := apart => apart.read same

-- Each layer can still be asked for.
theorem byLayers ∀ (a b: Nat) (same: a = b) (fact: (a != b) = True): Void := fact.read.read same
