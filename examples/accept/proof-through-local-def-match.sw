-- A `match` named with a local `def` computes in a proof later in the same
-- body: the local definition is admitted before the body is checked again
-- (accept/proof-through-body-match.sw is the same `match` unnamed).
type Fixed = { f: Nat → Nat, ok: ∀ (n: Nat) => f n = n }

def fixed (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): Fixed :=
  def f (n: Nat): Nat := match n with
    | Zero => Zero
    | Succ m => g (Succ m)
  {
    f = f,
    ok = match
      | Zero => byComputing
      | Succ m => rewrite h (Succ m)
  }
