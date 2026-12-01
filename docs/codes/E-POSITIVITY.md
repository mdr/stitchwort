# E-POSITIVITY: Data type used in a negative position

A data type may not appear to the left of an arrow inside its own constructors, which would let a proof of falsehood be written.

```sw broken
type Bad = | MkBad (f: Bad → Nat)
```

```sw fixed
type Good = | MkGood (n: Nat)
```
