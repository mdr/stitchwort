# L-NONEMPTY-BRACKETS: A non-empty list written as a constructor or record

A hint: `NonEmptyList.singleton x`, and the record `{ head = x, tail = [y, z] }` with a list literal as its tail, are the list literals `[x]` and `[x, y, z]` where a `NonEmptyList` is already expected. The record is the same term, but the singleton is a call, so its fix moves hashes through the edited declarations. `lint --fix=nonempty-brackets` writes the brackets.

```sw broken
import Std (Nat, NonEmptyList)

def one (n: Nat): NonEmptyList Nat := NonEmptyList.singleton n
```

```sw fixed
import Std (Nat, NonEmptyList)

def one (n: Nat): NonEmptyList Nat := [n]
```
