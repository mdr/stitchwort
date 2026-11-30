-- expect-error: E-ARITHMETIC
-- An equation between `new` values is read as one between their `.value`s,
-- but a product of two unknowns is still an atom: the message names the
-- goal as `arithmetic` reads it and the product as outside the fragment.
import Std (Nat)

type Seconds = new Nat

theorem sameFromProduct ∀ (a b: Seconds) (h: a.value * b.value = 6): a = b := arithmetic
