-- expect-error: E-REFL
-- A `match` in a body that calls its own declaration is defined together
-- with it, so it doesn't compute while the declaration is checked: the
-- `byComputing` below can't see `f 0` is `0`, and a note says why
-- (accept/proof-through-let-match.sw computes, calling nothing pending).
def r (n: Nat): Nat :=
  let f: Nat → Nat := match
    | Zero => Zero
    | Succ m => r m
  let ok: f 0 = 0 := byComputing
  f n
