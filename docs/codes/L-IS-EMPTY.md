# L-IS-EMPTY: A list's length compared with zero

A warning: `xs.length == 0`, or `0 == List.length xs`, on a list asks whether it is empty, which `xs.isEmpty` says without walking the whole list. `List.lengthEqZeroIsEmpty` proves the two equal, and `lint --fix=is-empty` writes the plain form, whose result is worth checking. The hint shows the rewrite written with the code's own names and expressions.

```sw broken
import Std (List, Nat)

def none (xs: List Nat): Bool := xs.length == 0
```

```sw fixed
import Std (List, Nat)

def none (xs: List Nat): Bool := xs.isEmpty
```
