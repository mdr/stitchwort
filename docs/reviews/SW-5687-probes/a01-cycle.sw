-- occurs check against eta: p = (p.fst, p.snd) is true, never a cycle
theorem bad: ∀ (p: (Nat, Nat)) => p = (p.fst, p.snd) → Void
  | p, ()

theorem boom: Void := bad (0, 1) byComputing
