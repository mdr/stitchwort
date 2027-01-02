-- expect-error: E-CASES
-- Only a fact with no variables is decided (docs/proposals/cases-closing.md
-- §4.1, step 3). `held` mentions `n`, so `cases` doesn't ask its decision
-- procedure, though `four n` ignores `n` and the decision would compute: with
-- `four 0` it is refuted. Without the inner `¬`, what is denied holds by its
-- shape, which needs no decision.
import Std (Nat)

type Dir = | Up | Down | Left | Right

def four (n: Nat): Nat := 4

theorem mentionsVariable ∀ (n: Nat) (held: ¬(Up = Up ∧ ¬(Up = Down ∧ four n = 4))): Void := cases
