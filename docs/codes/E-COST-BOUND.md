# E-COST-BOUND: A cost bound that can't be stated

`t ∈ O(g) where n := …` says that some constants `c` and `d` make `t args ≤ c * g + d` for every argument (docs/syntax.md, "Time bounds"). The sizes after `where` are written in `t`'s parameters, so `t` must be a function to `Nat` with named parameters, usually a time function `f.time`. This error is for a `t` that isn't one: a function to something else (often `f` written for `f.time`), one with no arguments left once the `where` has fixed some, one whose later parameters' types mention earlier ones, which the bound can't range over, or one with an implicit or `auto` parameter after an explicit one. Leading implicit and `auto` parameters are fine: the bound is stated for every type and every instance.

It is also the error for a cost after `where` that can't be stated. `x costs ≤ e` is about `t`'s parameter `xTime`, what a call of `x` costs: the error is for an `x` that `t` has no such parameter for (the function never calls it; a note lists the costs it has), an `xTime` that isn't a function to `Nat`, and a cost stated twice, as `compare costs ≤ c, compareTime := a b => c`.

```sw broken
import Std (List, Nat, Cost)
import Std.Cost (O)

def pair (n: Nat): List Nat := [n, n]

theorem pairConstant: pair ∈ O (1) := ?
```

```sw fixed
import Std (List, Nat, Cost)
import Std.Cost (O)

def pair (n: Nat): List Nat := [n, n]

theorem pairConstant: pair.time ∈ O (1) := Cost.ofLe _ _ 0 1 (n => byComputing)
```
