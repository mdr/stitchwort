# L-SUM-BY: A map straight into a sum

A hint: `xs.map f |> .sum`, `(xs.map f).sum`, `xs |> .map f |> .sum`, `List.sum (xs.map f)` and `xs.map f |> List.sum`, on a list, a `NonEmptyList` or a `Vec` of numbers, build a whole list of the mapped values only to add them up. `xs.sumBy f` adds as it goes, in one pass with no intermediate list. `List.sumMap` proves the two equal, and `lint --fix=sum-by` writes the short form, whose result is worth checking.  It stays quiet in a definition that only theorems, `Prop`-valued definitions and tests use, directly or through other such definitions: the hint is about speed, and nothing runs that definition. The uses are read from the namespace's own declarations, by name (SW-6839).

A `Set` is not covered: `set.map f` is a set, so equal results collapse before the sum, and `set.sumBy f` (which adds `f` over every element) can be a different number. Nor is a `map` whose result is named and used again.

The hint stays silent in a theorem and in a `Prop`-valued definition: they state the `map`-then-`sum` form for proofs to unfold, and nothing is computed there. Allow it with `@[allow "sum-by"]` in a definition that keeps the form on purpose.

`s.toList.map f |> .sum` on a `Set` and `m.toList.map f |> .sum` on a `Map` fire like any list, and the fix writes `s.toList.sumBy f`. When the values added are `Nat`s, `s.sumBy f` and `m.sumBy (key value => …)` skip the list too (`Set.sumByToList`, `Map.sumByToList`), and the hint says so in its note. They are not the fix because the lint doesn't read the type of the sum: `Set.sumBy` and `Map.sumBy` return `Nat` only.

```sw broken
import Std (List, Nat)

def squares (xs: List Nat): Nat := (xs.map (x => x * x)).sum
```

```sw fixed
import Std (List, Nat)

def squares (xs: List Nat): Nat := xs.sumBy (x => x * x)
```
