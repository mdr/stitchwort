-- expect-error: E-TYPE-MISMATCH
-- A function left as `_` and applied to the same variable twice, `?cost key
-- key`: against `less key 0` it could be `a b => less a 0`, `a b => less b
-- 0` or `a b => less key 0`, so none is chosen and it has to be written
-- (SW-5770).

def less (a b: Nat): Nat := a - b

theorem lessAtMost ∀ (a b: Nat): less a b ≤ a := arithmetic []

theorem onDiagonal ∀ (key: Nat) (cost: Nat → Nat → Nat) (bound: Nat)
    (cheap: cost key key ≤ bound):
    cost key key ≤ bound :=
  cheap

theorem lessZero ∀ (key: Nat): less key 0 ≤ key := onDiagonal key _ key (lessAtMost key 0)
