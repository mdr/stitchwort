-- expect-error: E-ARITY
-- `J` takes a motive, a base case and a proof. A fourth argument, even
-- with the first three in brackets, is an arity error; the message counts
-- what was written and says to bind `J`'s result first (see `Bag.sameCounts`
-- in std).
theorem applied (a b: Nat) (p: a = b) (q: a = a): b = b :=
  (J (y e => ∀ (r: a = a) => y = y) (r => byComputing) p) q
