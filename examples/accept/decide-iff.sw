-- An iff is decided when both its sides are: `Decidable.iff` tests that the
-- two tests agree, so `byDecision` proves a closed `↔` and refutes a false
-- one, and `cases` closes each case of an open one.
import Std (byDecision)

type Dir = | Up | Down

theorem sameUp: (Up == Up) = True ↔ Up = Up ∨ Up = Down := byDecision

theorem notSameUpDown: ¬((Up == Down) = True ↔ Up = Up) := byDecision

theorem sameIsEqual ∀ (a b: Dir): (a == b) = True ↔ a = b := cases
