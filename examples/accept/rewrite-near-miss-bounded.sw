-- expect-warning: W-REWRITE-UNCONFIRMED
-- A `rewrite` in a goal too large to compute keeps the occurrence shown,
-- though the goal also shows near misses that take computing to tell apart
-- from the rule's left side (SW-5996). `at 3001 * at 2999` is not `at 3000 *
-- at 3000`, but only `Nat.pow x 3001` against `Nat.pow x 3000`, computed,
-- says so; each such comparison now gets a bounded share of the budget, and
-- one past it is left as a possible copy, which the warning covers. Before,
-- the two near misses spent the whole budget and the `rewrite` ran out
-- (E-RESOURCE). The warning is the one any `rewrite` in a goal this large
-- gives: `spread` computes to 2^24 parts.
import Std (List, Mod, Nat)

def spread [n: Nat] (y: Mod n): Mod n :=
  let x0 := y + y
  let x1 := x0 + x0
  let x2 := x1 + x1
  let x3 := x2 + x2
  let x4 := x3 + x3
  let x5 := x4 + x4
  let x6 := x5 + x5
  let x7 := x6 + x6
  let x8 := x7 + x7
  let x9 := x8 + x8
  let x10 := x9 + x9
  let x11 := x10 + x10
  let x12 := x11 + x11
  let x13 := x12 + x12
  let x14 := x13 + x13
  let x15 := x14 + x14
  let x16 := x15 + x15
  let x17 := x16 + x16
  let x18 := x17 + x17
  let x19 := x18 + x18
  let x20 := x19 + x19
  let x21 := x20 + x20
  let x22 := x21 + x21
  let x23 := x22 + x22
  x23

def power [n: Nat] (xs: List Nat) (e: Nat): Mod n :=
  (xs.map (x => Mod.ofNat (Nat.pow x e))).foldLeft Mod.zero (acc v => acc + v)

theorem nearMiss ∀ [n: Nat] (xs: List Nat)
    (r: Mod n)
    (product: ∀ (a b: Nat) => (power xs a: Mod n) * power xs b = r):
    let at := (e: Nat) => (power xs e: Mod n)
    at 3001 * at 2999 - at 2999 * at 3001 + at 3000 * at 3000 + spread (at 1)
      = at 3001 * at 2999 - at 2999 * at 3001 + r + spread (at 1) :=
  rewrite product 3000 3000
