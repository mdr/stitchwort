-- expect-error: E-TYPE-MISMATCH
-- `at` is a variable here, and `rewrite repeatedly [step start] at closes`
-- reads it as the keyword with `closes` (which is in scope) as the hypothesis
-- to rewrite, so the rule is looked for in `closes`'s type and finds nothing.
-- A rule that finds nothing is skipped, so the error is the unchanged `closes`
-- not fitting the goal; a note says what `at` was read as.
import Std (Nat)

theorem step ∀ (start at: Nat): start + Succ at = Succ (start + at) := Nat.addSucc start at

theorem regroup ∀ (start at: Nat) (closes: 0 = 0): start + at = at + start := rewrite repeatedly [step start] at closes
