# L-OPTION-MAP: A `match` on an `Option` that is `.map` or `.flatMap`

A hint: a `match` on an `Option` with `None => None` and `Some x => e`, with no guards and a plain variable, is `o.map (x => e')` when `e` is `Some e'` (including `Some { … }`, the record `{ … }` becoming the lambda's body), and `o.flatMap (x => e)` otherwise. The library defines both methods by those alternatives. `lint --fix=option-map` writes the call; the two terms are convertible, so hashes may move through the edited declarations. The hint shows the rewrite written with the code's own names and expressions.  It stays quiet where the `Some` arm calls the definition or its mutual group (under `.map` or `.flatMap` the call is no longer a tail call, nor an argument the checker sees decrease), and on a definition's whole body, where the arms are what its equations and proofs case on (the rule `L-MATCH-SOME` has too; SW-6839).

```sw broken
import Std (Nat, Option)

def bump (found: Option Nat) (step: Nat): Option Nat :=
  let amount := step * 2
  match found with
    | None => None
    | Some n => Some (n + amount)
```

```sw fixed
import Std (Nat, Option)

def bump (found: Option Nat) (step: Nat): Option Nat :=
  let amount := step * 2
  found.map (n => n + amount)
```
