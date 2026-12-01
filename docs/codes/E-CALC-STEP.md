# E-CALC-STEP: A step doesn't prove what its line says

Each line of a `calc` is proved by the term after `:=`, and this one proves a different proposition; a line with no `:=` has to hold by computation alone. Give the step a proof of exactly the equation its line states, or correct the line.

```sw broken
theorem bad (n: Nat) (m: Nat): n + m = m + n :=
  calc n + m
    _ = m + n := byComputing
```

```sw fixed
theorem good (n: Nat): n + 0 = n :=
  calc n + 0
    _ = n := byComputing
```
