type Small = | MkSmall (n: Nat) (ok: n = n)
type Tagged = | MkTagged (n: Nat) (ok: 0 = 0) (m: Nat)
theorem fine ∀ (s: Small) (h: s.n = s.n): s = MkSmall s.n h := byComputing
theorem bad ∀ (s t: Small): s = t := byComputing
theorem bad2 ∀ (s t: Small) (h: s.n = t.n): s = t := byComputing
theorem bad3 ∀ (s: Tagged) (h: 0 = 0): s = MkTagged s.n h s.n := byComputing
