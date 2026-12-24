-- expect-error: E-REFL

-- `rewrite h` replaces `n` by `0` in the goal and closes what is left with
-- `byComputing`. What is left here is `0 = 1`, which nothing proves: a
-- rewrite never makes a false goal true.
theorem zeroIsOne ∀ (n: Nat) (h: n = 0): n = 1 := rewrite h
