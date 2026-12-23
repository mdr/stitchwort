# L-FLAT-MAP: A map straight into a concat

A hint: `xs.map f |> .concat`, `(xs.map f).concat`, `xs |> .map f |> .concat`, `List.concat (xs.map f)` and `xs.map f |> List.concat`, on a list or a `NonEmptyList`, build a whole list of lists only to join it. `xs.flatMap f` joins as it goes, in one pass. `List.flatMapEqConcatMap` proves the two equal, and `lint --fix=flat-map` writes the short form, whose result is worth checking. With an `f` that performs abilities the two say the same: `flatMap` calls `f` on the same elements in the same order. It stays quiet in a definition that only theorems, `Prop`-valued definitions and tests use, directly or through other such definitions: the hint is about speed, and nothing runs that definition. The uses are read from the namespace's own declarations, by name, as for [`L-SUM-BY`](L-SUM-BY.md).

A mapped list that is named and used again is not covered, and neither is a `map` with more arguments.

The hint stays silent in a theorem and in a `Prop`-valued definition: they state the `map`-then-`concat` form for proofs to unfold, and nothing is computed there. Allow it with `@[allow "flat-map"]` in a definition that keeps the form on purpose.

```sw broken
import Std (List, Nat)

def doubled (xs: List Nat): List Nat := (xs.map (x => [x, x])).concat
```

```sw fixed
import Std (List, Nat)

def doubled (xs: List Nat): List Nat := xs.flatMap (x => [x, x])
```
