# E-NOT-OPAQUE: An unfolding list names a definition that isn't opaque

A definition that isn't opaque always unfolds, so it has no place in an `unfolding` clause.

```sw broken
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleThree: double 3 = 6 unfolding double := byComputing
```

```sw fixed
import Std (Nat)

def double (n: Nat): Nat := n + n

theorem doubleThree: double 3 = 6 := byComputing
```
