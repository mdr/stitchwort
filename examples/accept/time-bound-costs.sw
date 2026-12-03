-- `compare costs ≤ c` after a bound's `where` says what a call of
-- `compare` costs: at most `c`, whatever its arguments. The statement then
-- holds for every comparison that costs no more, and a proof takes the cost
-- function and the fact about it as its first two arguments.
import Std (Cost, List, Nat, Ord, Set)
import Std.Cost (O)

def distinct [auto ord: Ord k] (xs: List k): Nat := xs.toSet.size

theorem distinctTime ∀ [auto ord: Ord k] (xs: List k) (compareTime: k → k → Nat):
    distinct.time xs compareTime ≤ Set.fromList.time xs compareTime + 9 :=
  arithmetic

theorem distinctBound ∀ (c: Nat): distinct.time ∈ O (n * Nat.log2 n) where n := xs.length, compare costs ≤ c :=
  compareTime cheap =>
    Cost.mono _ _ _ (Cost.add _ _ _ (Set.fromListTimeBound c compareTime cheap) (Cost.const _ 9)) (xs =>
      distinctTime xs compareTime)

-- The same statement with the parameters and the functions written out.
theorem distinctBoundLong ∀ (c: Nat) [k: Type] [auto ord: Ord k] (compareTime: k → k → Nat)
    (cheap: ∀ (a b: k) => compareTime a b ≤ c):
    Cost.O ((xs: List k) => xs.length * Nat.log2 xs.length) ((xs: List k) => distinct.time xs compareTime) :=
  distinctBound c compareTime cheap

-- At one key type, with the comparison's real cost and the lemma that
-- bounds it.
theorem distinctNatBound: Cost.O ((xs: List Nat) => xs.length * Nat.log2 xs.length) (xs =>
      distinct.time xs Nat.compare.time) :=
  distinctBound 3 Nat.compare.time Nat.compareTimeAtMost

-- A comparison that costs exactly `c` is one that costs at most `c`.
theorem distinctExactBound ∀ (c: Nat) [k: Type] [auto ord: Ord k]:
    Cost.O ((xs: List k) => xs.length * Nat.log2 xs.length) ((xs: List k) => distinct.time xs (a b => c)) :=
  distinctBound c (a b => c) (a b => Nat.leRefl c)

-- The cost of a function argument is stated the same way, and a literal
-- will do for the number.
theorem mapLinear: List.map.time ∈ O (n) where n := xs.length, f costs ≤ 5 := fTime cheap =>
  Cost.ofLe _ _ 6 1 (args =>
    arithmetic [List.mapTimeIs args.fst args.snd fTime, List.sumByAtMost args.fst fTime 5 (x inside => cheap x)])
