# L-PRODUCT-BY: A map straight into a product

A hint: `xs.map f |> .product`, `(xs.map f).product`, `xs |> .map f |> .product`, `List.product (xs.map f)` and `xs.map f |> List.product`, on a list or a `NonEmptyList` of numbers, build a whole list of the mapped values only to multiply them. `xs.productBy f` multiplies as it goes, in one pass with no intermediate list. `List.productMap` proves the two equal, and `lint --fix=product-by` writes the short form, whose result is worth checking. It stays quiet in a definition that only theorems, `Prop`-valued definitions and tests use, directly or through other such definitions: the hint is about speed, and nothing runs that definition. The uses are read from the namespace's own declarations, by name, as for [`L-SUM-BY`](L-SUM-BY.md).

A mapped list that is named and used again is not covered, and neither is a `map` with more arguments.

The hint stays silent in a theorem and in a `Prop`-valued definition: they state the `map`-then-`product` form for proofs to unfold, and nothing is computed there. Allow it with `@[allow "product-by"]` in a definition that keeps the form on purpose.

```sw broken
import Std (List, Nat)

def factors (xs: List Nat): Nat := (xs.map (x => x + 1)).product
```

```sw fixed
import Std (List, Nat)

def factors (xs: List Nat): Nat := xs.productBy (x => x + 1)
```
