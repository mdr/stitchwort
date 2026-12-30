-- expect-error: E-INDEX-STUCK
-- Two indices, the two halves of one field: `(0, 1)` gives both. Pairs with
-- `noneAtZeroOne` in accept/index-pairs-and-literals.sw.
type At: Nat → Nat → Type =
  | Mk (p: (Nat, Nat)): At p.fst p.snd

def bad: At 0 1 → Void
  | ()

theorem boom: Void := bad (Mk (0, 1))
