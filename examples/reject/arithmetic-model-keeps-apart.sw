-- expect-error: E-ARITHMETIC
-- The values an `arithmetic` that fails shows keep to every fact it lists,
-- `a ≠ b` too where nothing else says anything of `a` and `b`: never `a = 0`
-- beside `b = 0` (SW-7791).
theorem apart ∀ (a b c d: Nat) (e f: Int) (h: a ≠ b) (k: b ≠ 0) (l: e ≠ f) (m: f ≠ 0): c ≤ d := arithmetic
