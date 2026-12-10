# L-ARROW-LIST: A `<-` block over a list that a comprehension says directly

A hint: a block that reads a `List` with `let p <- xs` goes through each element, which a list comprehension says directly. Each `let p <- xs` is a generator `p in xs`, an `if c then … else []` around the last line a guard `if c`, and a last line `[e]` the result `=> e`; any other last line is a spread result, `=> ..e`. So `let x <- xs; let y <- ys; if c then [r] else []` is `[for x in xs, y in ys, if c => r]`. There is no fix: the arrows are nested `List.flatMap`s and the comprehension ends in a `List.map` or `List.filterMap`, equal by `List.mapIsFlatMap` but not the same term, so the hint shows the comprehension, written with the block's own names and expressions (the template `[for p in xs => e]` where they can't be moved as written, such as with a `let` line between the arrows), and the edit is the author's (docs/syntax.md, "List comprehensions").

```sw broken
import Std (List, Nat)

def pairs (xs ys: List Nat): List (Nat, Nat) :=
  let x <- xs
  let y <- ys
  if x < y then [(x, y)] else []
```

```sw fixed
import Std (List, Nat)

def pairs (xs ys: List Nat): List (Nat, Nat) := [for x in xs, y in ys, if x < y => (x, y)]
```
