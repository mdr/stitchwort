# E-VEC-LENGTH: A `Vec` literal of the wrong length

Where a `Vec a n` is expected, brackets build one, and their number of items is its length: `[1, 2, 3]` is a `Vec Nat 3`. When `n` is a known number, the literal must have exactly that many items, or, with spreads, no more than that many besides them. Add or remove items, or change the expected length. With spreads, the length adds their lengths in order: `[..u, ..v]` has length `n + m`, and lengths are compared by computing, so it is not a `Vec a (m + n)`: `m + n` equals `n + m` only by `Nat.addComm`. Write the spreads in the order of the expected length, or cast the vector along the theorem with `Vec.cast`: `v.cast (Nat.addComm n m)` turns a `Vec a (n + m)` into a `Vec a (m + n)`.

```sw broken
import Std (Vec)

def four: Vec Nat 4 := [1, 2, 3]
```

```sw fixed
import Std (Vec)

def four: Vec Nat 4 := [1, 2, 3, 4]
```
