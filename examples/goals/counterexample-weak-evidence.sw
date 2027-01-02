-- A false statement whose hypothesis only short lists satisfy (SW-903):
-- the numbers from 0 to 29 are a counterexample, but random lists that long
-- are almost never increasing, and working one out from the hypothesis takes
-- more steps than it has (SW-9376), so the search finds none. It doesn't say so
-- as if it were good evidence: `check --counterexamples --verbose` says the
-- hypotheses held only for inputs of a few constructors, far fewer than the
-- inputs made, and calls it weak evidence
-- (crates/driver/tests/proofs/counterexamples.rs).
import Std (List, Nat)

def increasing: List Nat → Bool
  | [] => True
  | [_] => True
  | [a, b, ..rest] => a < b && increasing [b, ..rest]

theorem shortIncreasing ∀ (xs: List Nat) (h: increasing xs = True): xs.length < 30 := ?
