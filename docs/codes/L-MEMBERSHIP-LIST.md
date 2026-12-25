# L-MEMBERSHIP-LIST: A list or condition membership test written as `contains`

A hint, in two places where `∈` is convertible with the test but not the same term, so hashes may move.

As a condition (of an `if` or a guard, or a side of `&&` or `||`), `s.contains x` on a list, a set, a map, a bag or a bimap is `x ∈ s`, and `!s.contains x` is `x ∉ s`: a proposition decided by that test, which a proof in the branches, or on the right of `&&` or `||`, then knows. Anywhere else a set's, a map's, a bag's or a bimap's test is the same term as `x ∈ s`, and `L-MEMBERSHIP`'s.

On a list, anywhere: `xs.contains x`, or `List.contains xs x`, checked against `Bool` on a list, is `x ∈ xs`, and `!xs.contains x` is `x ∉ xs`. Where a `Bool` is expected, `x ∈ xs` is decided by `List.decMem`, whose test is `xs.contains x`, so the two are convertible but not the same term, and hashes may move. Not reported in a theorem, or in a `calc`, `rewrite` or other proof form of a program: the test there copies a program's term, which `x ∈ xs` would no longer match. A list's `xs.contains x = True` in a statement is left alone: it is not `List.Mem x xs`, they are only proved equal.  It stays quiet where the rewrite would be circular or not defined yet: in the definition of `List.decMem`, the decider `∈` goes through, itself, in a declaration it is built on, and in the library files and the core loaded before it (the hint names a library definition, which there is not available to write; SW-6839).

```sw broken
import Std (Bool, List, Nat)

def has (xs: List Nat) (x: Nat): Bool := xs.contains x
```

```sw fixed
import Std (Bool, List, Nat)

def has (xs: List Nat) (x: Nat): Bool := x ∈ xs
```
