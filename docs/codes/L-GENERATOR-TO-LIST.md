# L-GENERATOR-TO-LIST: A `NonEmptyList`'s `.toList` as a comprehension's source

A hint: a comprehension's generator reads a `NonEmptyList` through its `toList` already, so `for x in xs.toList` is `for x in xs`, the same term, and `lint --fix=generator-to-list` writes it, keeping every hash.

```sw broken
import Std (List, Nat, NonEmptyList)

def doubled (xs: NonEmptyList Nat): List Nat := [for x in xs.toList => x * 2]
```

```sw fixed
import Std (List, Nat, NonEmptyList)

def doubled (xs: NonEmptyList Nat): List Nat := [for x in xs => x * 2]
```
