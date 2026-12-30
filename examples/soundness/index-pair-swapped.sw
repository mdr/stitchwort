-- expect-error: E-NOT-EMPTY
-- `p = (p.snd, p.fst)` holds for some pairs, such as `(1, 1)`: that `p` is
-- under projections on the other side is no cycle that would make the equation
-- empty. Pairs with `apart` in accept/index-pairs-and-literals.sw, where the
-- halves conflict.
theorem bad: ∀ (p: (Nat, Nat)) => p = (p.snd, p.fst) → Void
  | p, ()

theorem boom: Void := bad (1, 1) byComputing
