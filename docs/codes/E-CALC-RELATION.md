# E-CALC-RELATION: `≤` or `<` chained on a type it isn't on

Only `=` steps work at any type; `≤` and `<` are on `Nat` for now, and this chain uses one on another type. Use `=` steps throughout, or state the claim with `=`.

```sw broken
theorem bad (xs: List Nat) (ys: List Nat) (h: xs = ys): xs = ys :=
  calc xs
    _ = ys := h
    _ ≤ ys
```

```sw fixed
theorem good (xs: List Nat) (ys: List Nat) (h: xs = ys): xs = ys :=
  calc xs
    _ = ys := h
```
