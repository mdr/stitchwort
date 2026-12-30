-- expect-error: E-INDEX-STUCK
-- The constructor's index is a projection of its field, which may be 0: no
-- conflict with `0`, as `(0, 1)` shows. Pairs with `noneAtZero` in
-- accept/index-pairs-and-literals.sw.
type At: Nat → Type =
  | Mk (q: (Nat, Nat)): At q.fst

def bad: At 0 → Void
  | ()

theorem boom: Void := bad (Mk (0, 1))
