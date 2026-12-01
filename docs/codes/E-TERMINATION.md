# E-TERMINATION: Recursion that can't be shown to terminate

A recursive call isn't on a structurally smaller argument and no `decreasing` measure was given, so the definition might loop forever, which the logic can't allow. Match on the argument so the call is on a part of it, or add a measure.

```sw broken
def halvings (n: Nat): Nat := if n ≤ 1 then 0 else 1 + halvings (n / 2)
```

```sw fixed
def halvings (n: Nat): Nat decreasing n := if n ≤ 1 then 0 else 1 + halvings (n / 2)
```
