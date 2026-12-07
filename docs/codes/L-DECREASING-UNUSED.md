# L-DECREASING-UNUSED: A `decreasing` annotation the definition doesn't need

A warning: the definition's recursion is already accepted without the annotation, so it says nothing. Remove it. There is no fix, since dropping a termination hint is the author's call.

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
