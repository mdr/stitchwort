-- expect-error: E-REWRITE-NOTHING
-- A `match` in a declaration's body is turned into its own function only
-- once the body is done, so the proof field can't compute `f n` through it:
-- the goal shows `(match …)`, and a note says to name it with a local `def`
-- (accept/proof-through-local-def-match.sw).
type Fixed = { f: Nat → Nat, ok: ∀ (n: Nat) => f n = n }

def fixed (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n): Fixed := {
  f = match
    | Zero => Zero
    | Succ m => g (Succ m),
  ok = match
    | Zero => byComputing
    | Succ m => rewrite h (Succ m)
}
