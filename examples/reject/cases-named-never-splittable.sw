-- expect-error: E-CASES
-- `h` mentions the named `n`, so it is classified once `n` is split; there it
-- is still an equation, which isn't data, an `∨` or a `Bool`: the error is
-- the one `cases h` gives, with the type `h` has in that case.
import Std (Nat)

theorem isSeven ∀ (n m: Nat) (h: n = m): n = 7 := cases n, h
