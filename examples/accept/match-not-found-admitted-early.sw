-- expect-warning: W-MATCH-NOT-FOUND
-- A local definition the body needs finished (`ok` rewrites with `go 1`'s
-- computation) is admitted before the body is checked again, and isn't
-- checked again itself: the warning its named `match` gave the first time,
-- on an expression its goal doesn't contain, is still reported.
import Std (Nat)

def r (g: Nat → Nat) (h: ∀ (n: Nat) => g n = n) (n: Nat): Nat :=
  def go (k: Nat): Nat := match k with
    | Zero => Zero
    | Succ m =>
      let same: m = m := match c: g m with
        | Zero => byComputing
        | Succ _ => byComputing
      g (Succ m)
  let ok: go 1 = 1 := rewrite h 1
  go n
