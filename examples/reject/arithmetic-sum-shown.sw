-- expect-error: E-ARITHMETIC
-- The message writes the sums as sums, not as the `foldLeft`s they unfold to.
import Std (List, Nat)

theorem same ∀ (xs ys: List Nat) (known: xs.sum = 3): (xs ++ ys).sum = xs.sum + ys.sum := arithmetic
