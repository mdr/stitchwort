# L-DECREASING-UNUSED: A `decreasing` annotation the definition doesn't need

A warning: the definition has a `decreasing` annotation but never calls itself, so there is no recursion for the measure to justify. Remove it. There is no fix, since dropping a termination hint is the author's call.

```sw broken
import Std (Nat)

def pointless (n: Nat): Nat
    decreasing n
:=
  n + 1
```

```sw fixed
import Std (Nat)

def pointless (n: Nat): Nat := n + 1
```
