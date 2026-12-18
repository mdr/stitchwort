-- expect-error: E-REFL
-- The rule replaces both `f n`, not only the one the author meant, so
-- `byComputing` is left with `n + n = n + 1`, and the error says how many
-- occurrences the rewrite replaced.
theorem bad (f: Nat → Nat) (n: Nat) (h: f n = n): f n + f n = n + 1 :=
  rewrite h
