# L-COMPREHENSION: A nested `flatMap` that is a list comprehension

A hint: a `flatMap` whose lambda's body is a `map`, `flatMap` or `filterMap` over a lambda, to any depth, in the shape a list comprehension lowers to, is better written as one: `[for p in xs, q in ys => e]`. A conditional that only guards becomes `if c`, a `match some` becomes `some p in xs`, and a final `flatMap` over other work becomes a spread `=> ..body`. The hint shows the comprehension written with the nest's own names and expressions. The two are the same term, so `lint --fix=comprehension` keeps every hash.

```sw broken
import Std (List, Nat)

def pairs (xs ys: List Nat): List (Nat, Nat) := xs.flatMap (x => ys.map (y => (x, y)))
```

```sw fixed
import Std (List, Nat)

def pairs (xs ys: List Nat): List (Nat, Nat) := [for x in xs, y in ys => (x, y)]
```
