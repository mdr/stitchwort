# E-COMPARISON-CHAIN: An operator that can't be part of a chain of comparisons

`<` and `<=` chain with each other, and `>` with `>=`, but the two directions can't be mixed and `=`, `==`, `!=`, `in`, `⊆` and `⊇` can't chain at all, since `a = b = c` would not mean what it looks like. Write the comparisons separately, joined with `∧` (`&&`): `a ⊆ b ∧ b ⊆ c`.

```sw broken
def bad (a b c: Nat): Bool := a == b == c
```

```sw fixed
def ordered (a b c: Nat): Bool := a <= b && b <= c
```
