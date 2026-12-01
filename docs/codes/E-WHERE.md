# E-WHERE: `where` isn't part of Stitchwort

Stitchwort has no `where` clause, so a helper written under it is refused at the keyword. Declare the helper with a local `def` in the body's block, before the result, and return what the body computes.

```sw broken
def doubled (n: Nat): Nat := go n
  where
    go (m: Nat): Nat := m + m
```

```sw fixed
def doubled (n: Nat): Nat :=
  def go (m: Nat): Nat := m + m
  go n
```
