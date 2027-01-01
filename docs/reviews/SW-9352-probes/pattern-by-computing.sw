-- `byComputing` in a pattern is a new variable, not the proof that both sides
-- are the same: nothing says so, and `is` is as it was.
import Std (Nat, Pair)
theorem first ∀ (a b c d: Nat) (is: (a, b) = (c, d)): a = c := match is with | byComputing => byComputing
