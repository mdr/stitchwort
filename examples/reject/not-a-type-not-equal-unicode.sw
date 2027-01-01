-- expect-error: E-NOT-A-TYPE
-- Written `≠`, so the message quotes `≠`, not `!=` (SW-3125).
theorem notEqualIsNot (a b: Nat) (c d: Bool): ((a < b) ≠ c) = d := byComputing
