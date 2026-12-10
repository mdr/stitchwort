# L-NAT-ORDER: A condition written `Nat.leq a b = True` or `= False`

A hint: an `if`'s condition, named or not, or a match guard written `Nat.leq a b = True` is `a ≤ b`, and `Nat.leq a b = False` is `b < a`. There is no quick fix: where a condition is decided, `a ≤ b` is decided by the order's own instance and `Nat.leq a b = True` by the `Bool` equation's, so the two terms differ, and a named condition's proof has the other proposition's type, so a use of it may need changing too.

```sw broken
import Std (Nat)

def atMost (a b: Nat): Nat := if Nat.leq a b = True then 1 else 0
```

```sw fixed
import Std (Nat)

def atMost (a b: Nat): Nat := if a ≤ b then 1 else 0
```
