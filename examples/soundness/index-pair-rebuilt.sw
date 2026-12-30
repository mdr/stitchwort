-- expect-error: E-NOT-EMPTY
-- `p = (p.fst, p.snd)` holds for every pair, by eta: that `p` is on both sides
-- is no cycle that would make the equation empty. Pairs with `apart` in
-- accept/index-pairs-and-literals.sw, where the halves conflict.
theorem bad: ∀ (p: (Nat, Nat)) => p = (p.fst, p.snd) → Void
  | p, ()

theorem boom: Void := bad (0, 1) byComputing
