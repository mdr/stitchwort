# L-SUM-BY: A map straight into a sum

A hint: `xs.map f |> .sum`, `(xs.map f).sum` and `xs |> .map f |> .sum`, on a list, a `NonEmptyList` or a `Vec` of numbers, build a whole list of the mapped values only to add them up. `xs.sumBy f` adds as it goes, in one pass with no intermediate list. `List.sumMap` proves the two equal, and `lint --fix=sum-by` writes the short form, whose result is worth checking.

A `Set` is not covered: `set.map f` is a set, so equal results collapse before the sum, and `set.sumBy f` (which adds `f` over every element) can be a different number. Nor is a `map` whose result is named and used again.

```sw broken
import Std (List, Nat)

def squares (xs: List Nat): Nat := (xs.map (x => x * x)).sum
```

```sw fixed
import Std (List, Nat)

def squares (xs: List Nat): Nat := xs.sumBy (x => x * x)
```
