-- A lambda's parameter whose type is left out, or written `_`, may be a
-- proof: its type isn't a `Type` parameter of a definition, so nothing
-- requires it to be data.

theorem viaHole ∀ (h: 1 = 1): 1 = 1 := ((x: _) => x) h

theorem viaLambda ∀ (n: Nat) (h: n = n): n = n := (x => x) h
