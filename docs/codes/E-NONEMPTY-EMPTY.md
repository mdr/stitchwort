# E-NONEMPTY-EMPTY: `[]` for a `NonEmptyList`

A `NonEmptyList` always has an element, so `[]` can never match one and can't build one. Write the pattern `[x, ..rest]`, which covers every non-empty list.

```sw broken
import Std (NonEmptyList)

def first: NonEmptyList Nat → Nat
  | [] => 0
  | [x, ..rest] => x
```

```sw fixed
import Std (NonEmptyList)

def first: NonEmptyList Nat → Nat
  | [x, ..rest] => x
```
