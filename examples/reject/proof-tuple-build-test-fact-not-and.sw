-- expect-error: E-NO-READING
-- `||` reads as `∨`, which a tuple doesn't build.
theorem t ∀ (x y: Nat) (hx: x < 5): (x < 5 || y < 5) = True := (hx, hx)
