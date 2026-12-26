-- expect-error: E-REFL
-- The error is about the last line. What `f`'s `x` is, nothing says, so
-- `.snd` still waits when the error is worded; wording it looks for how
-- `==` decides an equation of `Text`, which panicked (SW-8671).
theorem same ∀ (a b: Text): (if a == b then 1 else 2) = 3 :=
  let f := x => x.snd
  byComputing
