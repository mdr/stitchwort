-- expect-error: E-REWRITE-NOTHING
-- A `match` in a body that calls its own declaration doesn't compute while
-- the declaration is checked, so the `rewrite` can't find `g 0` in
-- `f 0 = 0`; a note says it calls `r`
-- (accept/proof-through-let-match.sw computes, calling nothing pending).
def r (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n) (n: Nat): Nat :=
  let f: Nat → Nat := match
    | Zero => g Zero
    | Succ m => r g h m
  let ok: f 0 = 0 := rewrite h 0
  n
