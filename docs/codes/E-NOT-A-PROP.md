# E-NOT-A-PROP: A theorem whose type isn't a proposition

A `theorem` states a proposition. A type such as `Nat` isn't one; use `def` for data.

```sw broken
theorem t: Nat := 1
```

```sw fixed
theorem t: 1 = 1 := byComputing
```
