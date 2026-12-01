-- expect-error: E-REFL
-- Eta by shape relates a pair to its own halves, never two unknown pairs.
theorem twoUnknowns ∀ (p q: (Nat, Bool)): p = q := byComputing
