-- Code over any field, through `Field`: the zero test goes through its
-- parent `DecEq`, `+` and `*` through its parent `CommutativeRing`, and the
-- generic lemmas apply. Used here at `Rat`.

import Std (Rat, Field, Eq, Void)

-- Solves `c * x = d` for `x`, or `None` when `c` is 0.
def solve [auto field: Field k] (c d: k): Option k := if nonzero: c ≠ Add.zero then Some (Field.inv c * d) else None

-- What `solve` returns does solve the equation.
theorem solveCorrect ∀ [auto field: Field k] (c d: k) (nonzero: c ≠ Add.zero): c * (Field.inv c * d) = d :=
  algebra [d * Field.mulInv c nonzero]

-- Cancelling a pivot, at `Rat`.
theorem pivot ∀ (a b: Rat) (h: a * Rat.fraction 2 3 = b * Rat.fraction 2 3): a = b :=
  Field.mulRightCancel a b (Rat.fraction 2 3) (zero => Void.impossible (arithmetic [Eq.cong Rat.num zero])) h

test "solving c * x = d over the rationals" :=
  solve (Rat.fraction 2 3) (Rat.fraction 4 1) == Some (Rat.fraction 6 1) ∧ solve Rat.zero Rat.one == None
