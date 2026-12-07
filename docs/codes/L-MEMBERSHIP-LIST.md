# L-MEMBERSHIP-LIST: A list membership test written as `contains`

A hint: `xs.contains x`, or `List.contains xs x`, checked against `Bool` on a list, is `x ∈ xs`, and `!xs.contains x` is `x ∉ xs`. Where a `Bool` is expected, `x ∈ xs` is decided by `List.decMem`, whose test is `xs.contains x`, so the two are convertible but not the same term, and hashes may move. A list's `xs.contains x = True` in a statement is left alone: it is not `List.Mem x xs`, they are only proved equal.

```sw broken
import Std (Bool, List, Nat)

def has (xs: List Nat) (x: Nat): Bool := xs.contains x
```

```sw fixed
import Std (Bool, List, Nat)

def has (xs: List Nat) (x: Nat): Bool := x ∈ xs
```
