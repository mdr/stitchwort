# L-MEMBERSHIP: A membership written as a predicate or a `contains` test

A hint: `List.Mem x xs`, `NonEmptyList.Mem x xs`, a set's, map's, bag's or bimap's `s.contains x = True`, and a `Bool` test `s.contains x` on one of these, are `x ∈ s`; a negation is `x ∉ s`. The symbol is the same term as these spellings, so `lint --fix=membership` keeps every hash. Not a list's `xs.contains x = True`, which is a different proposition, nor `s.contains x = False`. A `Bool` test that is a condition (of an `if` or a guard, or a side of `&&` or `||`) is `L-MEMBERSHIP-LIST`'s: `x ∈ s` there is a proposition, not the same term.

```sw broken
import Std (Nat, Set)

def has (s: Set Nat) (x: Nat): Bool := s.contains x
```

```sw fixed
import Std (Nat, Set)

def has (s: Set Nat) (x: Nat): Bool := x ∈ s
```
