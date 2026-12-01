-- expect-error: E-REFL
-- A pair is its halves in order, not swapped.
theorem swapped ∀ (p: (Nat, Nat)): p = (p.snd, p.fst) := byComputing
