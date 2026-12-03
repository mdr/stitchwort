# W-COST-UNBOUNDED: A bound that doesn't say what a function it calls costs

A warning. A function that calls a function argument, or a method of an interface it takes, has a time function with a parameter for what each call costs: `compareTime` for `compare`, `fTime` for an argument `f` (docs/syntax.md, "Time bounds"). A bound `f.time ∈ O (…)` that leaves such a parameter open, and doesn't mention it in the bound or a size, is claimed for a call of any cost, however slow. That is only true of a function that never makes the call, so the statement usually can't be proved. Say what the call costs after `where`: `compare costs ≤ c`, with `c` a parameter of the theorem. A bound that mentions the cost, such as `List.map.time ∈ O (xs.sumBy fTime + n) where n := xs.length`, gets no warning.

The example's bound is true only because `onNone` maps `f` over no items, so it never pays for a call. For a function that does call `f`, the statement without the cost can't be proved at all.

```sw broken
import Std (Cost, List, Nat)
import Std.Cost (O)

def onNone (f: Nat → Nat) (n: Nat): Nat := (List.map [] f).length + n

theorem onNoneBound: onNone.time ∈ O (1) := Cost.ofLe _ _ 0 20 (args => byComputing)
```

```sw fixed
import Std (Cost, List, Nat)
import Std.Cost (O)

def onNone (f: Nat → Nat) (n: Nat): Nat := (List.map [] f).length + n

theorem onNoneBound ∀ (c: Nat): onNone.time ∈ O (1) where f costs ≤ c :=
  fTime cheap => Cost.ofLe _ _ 0 20 (args => byComputing)
```
