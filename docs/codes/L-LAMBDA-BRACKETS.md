# L-LAMBDA-BRACKETS: A lambda's tuple pattern in brackets twice

A hint: a lambda's tuple pattern is already in brackets, `(a, b) => e`, so `((a, b)) => e` has a pair too many. `lint --fix=lambda-brackets` drops it, and every hash is kept: the two are the same term.

```sw broken
import Std (List, Nat, Pair)

def sums (pairs: List (Pair Nat Nat)): List Nat := pairs.map (((a, b)) => a + b)
```

```sw fixed
import Std (List, Nat, Pair)

def sums (pairs: List (Pair Nat Nat)): List Nat := pairs.map ((a, b) => a + b)
```
