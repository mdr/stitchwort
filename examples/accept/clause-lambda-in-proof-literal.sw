-- A clause lambda with a number pattern, written again in a proof, is the
-- program's own function, so the two sides compute alike. Two different
-- such functions wouldn't: a number pattern stops one unfolding to its
-- cases for the comparison (docs/core.md, "The equality rule") (SW-5213).
import Std (List, Nat)

def bump (xs: List Nat): List Nat :=
  xs.map (match
    | 0 => 1
    | n => n)

theorem bumpIsMap ∀ (xs: List Nat):
    bump xs
      = xs.map (match
        | 0 => 1
        | n => n) :=
  byComputing

-- Two identical lambdas in one body are one function too.
theorem twiceTheSame ∀ (xs: List Nat):
    xs.map (match
      | 0 => 1
      | n => n)
      = xs.map (match
        | 0 => 1
        | n => n) :=
  byComputing
