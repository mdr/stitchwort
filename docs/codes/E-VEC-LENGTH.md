# E-VEC-LENGTH: A `Vec` literal of the wrong length

Where a `Vec a n` is expected, brackets build one, and their number of items is its length: `[1, 2, 3]` is a `Vec Nat 3`. When `n` is a known number, the literal must have exactly that many items, or, ending with a spread `..v`, no more than that many before it. Add or remove items, or change the expected length.

```sw broken
import Std (Vec)

def four: Vec Nat 4 := [1, 2, 3]
```

```sw fixed
import Std (Vec)

def four: Vec Nat 4 := [1, 2, 3, 4]
```
