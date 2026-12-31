-- expect-error: E-ARITHMETIC
-- A sum beside a `foldLeft` that starts at 1: the note says that `.sum` is a
-- `foldLeft` too, whose start is what differs (SW-8220).
import Std (Add, List, Nat)

theorem same ∀ (xs: List Nat) (known: xs.sum = 3): xs.foldLeft 1 Add.add = 4 := arithmetic
