-- constructor index is a projection of a field: not a conflict with Zero
type At: Nat → Type = | Mk (q: (Nat, Nat)): At q.fst

def bad: At 0 → Void
  | ()

theorem boom: Void := bad (Mk (0, 1))
