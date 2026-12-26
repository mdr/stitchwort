-- `cases` doesn't choose between them, and names both (SW-8487).
namespace Visits
import Rooms (Pass)
import Std (Nat)

theorem cappedThen ∀ (rule: Nat → Prop) (most n: Nat) (small: rule n) (large: rule most): rule (Pass.capped most n) :=
  cases
