--| Day 3's time bounds, as far as they can be stated: the pieces of the
--| solvers that have a time function. Listing the pairs of `n` trees takes
--| exactly `(n + 1) * (n + 1)` calls, counting over a list is linear in a
--| test of bounded cost, and the corner arithmetic is constant. The solvers
--| themselves (`solvePart1.time`, `solvePart2.time`) have no time function
--| yet: `Set.contains` and `Set.insert` go through `Map.get` and
--| `Map.insert`, which compute with a quotient and have no declared time in
--| std (docs/syntax.md, "Declared times").

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Year2026.Day03 (..)
import Aoc.Common (Coords, Frame, YDown)
import Std (Bool, Cost, Int, List, Nat)
import Std.Cost (O)

theorem negAtMost ∀ (a: Int): Int.neg.time a ≤ 1 := match a with
  | Int.OfNat Zero => byComputing
  | Int.OfNat (Succ n) => byComputing
  | Int.NegSucc n => byComputing

theorem subNatNatFromAtMost ∀ (m n diff: Nat): Int.subNatNatFrom.time m n diff ≤ 4 := match diff with
  | Zero => byComputing
  | Succ k => byComputing

theorem addAtMost ∀ (a b: Int): Int.add.time a b ≤ 7 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => arithmetic [subNatNatFromAtMost m (Succ n) (Succ n - m)]
  | Int.NegSucc m, Int.OfNat n => arithmetic [subNatNatFromAtMost n (Succ m) (Succ m - n)]
  | Int.NegSucc m, Int.NegSucc n => byComputing

theorem mulAtMost ∀ (a b: Int): Int.mul.time a b ≤ 7 := match a, b with
  | Int.OfNat m, Int.OfNat n => byComputing
  | Int.OfNat m, Int.NegSucc n => arithmetic [negAtMost (Int.OfNat (m * Succ n))]
  | Int.NegSucc m, Int.OfNat n => arithmetic [negAtMost (Int.OfNat (Succ m * n))]
  | Int.NegSucc m, Int.NegSucc n => byComputing

theorem minusAtMost ∀ (a b: Location): Coords.minus.time a b ≤ 23 :=
  arithmetic [negAtMost b.x, negAtMost b.y, addAtMost a.x (-b.x), addAtMost a.y (-b.y)]

theorem plusAtMost ∀ (a b: Location): Coords.plus.time a b ≤ 19 := arithmetic [addAtMost a.x b.x, addAtMost a.y b.y]

theorem turnRightAtMost ∀ (a: Location): Coords.turnRight.time a ≤ 40 :=
  let up := Frame.up [frame := YDown.instFrame]
  arithmetic [mulAtMost up a.y, mulAtMost up a.x, negAtMost (up * a.x), addAtMost 0 (-(up * a.x))]

theorem pairsTimeIs ∀ (xs: List a): List.pairs.time xs = (xs.length + 1) * (xs.length + 1) := match xs with
  | [] => byComputing
  | [x, ..rest] =>
    let n := rest.length
    let mapped := List.mapTimeConstant rest (y => (x, y)) 0
    let joined := List.appendTimeIs (rest.map (y => (x, y))) rest.pairs
    let same := List.lengthMap rest (y => (x, y))
    let square: (n + 1 + 1) * (n + 1 + 1) = (n + 1) * (n + 1) + 2 * n + 3 := algebra
    arithmetic [pairsTimeIs rest, mapped, joined, same, square]

theorem succIfAtMost ∀ (n: Nat) (b: Bool): Nat.succIf.time n b ≤ 3 := cases b

theorem countTimeAtMost ∀ (xs: List a) (p: a → Bool) (pTime: a → Nat) (k: Nat)
    (most: ∀ (x: a) => pTime x ≤ k):
    List.count.time xs p pTime ≤ (k + 4) * xs.length + 2 :=
  let fold :=
    List.foldLeftTimeAtMost xs 0 (n x => Nat.succIf n (p x)) (n x => pTime x + Nat.succIf.time n (p x)) (k + 3) (n x =>
      arithmetic [most x, succIfAtMost n (p x)])
  arithmetic [fold]

theorem pairsQuadratic: List.pairs.time ∈ O (n * n) where n := xs.length := Cost.ofLe _ _ 3 1 (xs =>
  let n := xs.length
  let square: (n + 1) * (n + 1) = n * n + 2 * n + 1 := algebra
  arithmetic [pairsTimeIs xs, square, Cost.leSquare n])
