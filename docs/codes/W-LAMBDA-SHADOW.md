# W-LAMBDA-SHADOW: A lambda's first parameter hides a function

A lambda with two or more parameters starts with a plain name that is a function in scope, so `map xs => …` is a lambda with two parameters, the first named `map`, not a call of `map` with an argument lambda. Bracket the argument lambda, `map (xs => …)`, or rename the parameter. The warning doesn't stop the program from being accepted.

```sw broken
import List (map)
import Std (List, Nat)

def shadowed: (Nat → Nat) → List Nat → List Nat := map xs => List.map xs map
```

```sw fixed
import List (map)
import Std (List, Nat)

def shadowed: (Nat → Nat) → List Nat → List Nat := f xs => List.map xs f
```
