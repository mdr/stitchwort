-- A `match` written in a body computes in a proof later in the same body,
-- as it would named with a local `def`
-- (accept/proof-through-local-def-match.sw): when the body first fails,
-- the `match` is defined, and the body is checked again with it.
type Fixed = { f: Nat → Nat, ok: ∀ (n: Nat) => f n = n }

def fixed (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): Fixed := {
  f = match
    | Zero => Zero
    | Succ m => g (Succ m),
  ok = match
    | Zero => byComputing
    | Succ m => rewrite h (Succ m)
}
