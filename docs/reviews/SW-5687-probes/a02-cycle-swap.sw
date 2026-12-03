-- p = (p.snd, p.fst) holds for (1, 1)
theorem bad: ∀ (p: (Nat, Nat)) => p = (p.snd, p.fst) → Void
  | p, ()

theorem boom: Void := bad (1, 1) byComputing
