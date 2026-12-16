# L-MATCH-LAMBDA: A lambda that is `match |`

A warning: a lambda that only matches on its parameters, `x => match x with | p => e`, is the clause lambda `match | p => e`. `lint --fix=match-lambda` writes it, which is the same term, so no hash moves. A lambda that is a definition's whole body is left alone, as for `L-MATCHES`: the clause form would restate its equations.

```sw broken
import Std (List, Nat)

def fits (operators: List Nat): List Nat := operators.map (n =>
  match n with
    | 0 => 1
    | k => k)
```

```sw fixed
import Std (List, Nat)

def fits (operators: List Nat): List Nat := operators.map (match | 0 => 1 | k => k)
```
