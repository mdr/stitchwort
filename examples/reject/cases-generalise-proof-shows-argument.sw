-- expect-error: E-CASES
-- `cases` splits `f n` in a goal that passes it to `Option.get` with the
-- proof `h n` written in place. The proof is taken out as a variable for
-- the split, and the case that leaves `None` shows it as written in its
-- goal, `Some (h n byComputing).absurd = None`, not by the compiler-made
-- name (`proof`) that reads as a bare `proof`.
import Std (Option, Void)

theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat): Some ((f n).get (h n)) = f n := cases
