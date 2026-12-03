-- expect-warning: W-COST-UNBOUNDED
-- `onNone.time` takes `fTime`, what a call of `f` costs. `onNoneBound`
-- doesn't say what that is, so it claims a constant time for an `f` of
-- any cost. That is true here only because `onNone` maps `f` over no
-- items; for a function that really calls `f` such a statement can't be
-- proved, and the fix is `f costs ≤ c` after `where`. A bound that
-- mentions the cost, as `mapBound` does, gets no warning.
import Std (Cost, List, Nat)
import Std.Cost (O)

def onNone (f: Nat → Nat) (n: Nat): Nat := (List.map [] f).length + n

theorem onNoneBound: onNone.time ∈ O (1) := Cost.ofLe _ _ 0 20 (args => byComputing)

theorem mapBound: List.map.time ∈ O (xs.sumBy fTime + n) where n := xs.length :=
  Cost.ofLe _ _ 1 1 (args => arithmetic [List.mapTimeIs args.fst args.snd.fst args.snd.snd])
