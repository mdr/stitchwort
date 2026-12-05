-- expect-error: E-UNKNOWN-NAME
-- A name the library has both as a definition (`Text.split`) and as a
-- theorem (`DecEq.split`): in a proof, the theorem is the one meant.
theorem sameOrNot ∀ (x y: Nat): x = y ∨ x ≠ y := split x y
