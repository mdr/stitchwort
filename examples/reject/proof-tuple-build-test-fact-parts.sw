-- expect-error: E-TUPLE-PARTS
-- A tuple builds a test fact as the `∧` it reads as: `x < 5 && y < 5`
-- reads as two parts, so a third is one too many.
theorem t ∀ (x y: Nat) (hx: x < 5) (hy: y < 5): (x < 5 && y < 5) = True := (hx, hy, hy)
