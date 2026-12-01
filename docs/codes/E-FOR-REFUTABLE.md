# E-FOR-REFUTABLE: A comprehension's pattern doesn't match every element

A comprehension's generator takes every element of the list, so its pattern has to match them all. Write `some` before the pattern, `[for some Some x in items => x]`, to keep only the elements it matches.

```sw broken
import Std (List, Nat, Option)

def present (items: List (Option Nat)): List Nat := [for Some x in items => x]
```

```sw fixed
import Std (List, Nat, Option)

def present (items: List (Option Nat)): List Nat := [for some Some x in items => x]
```
