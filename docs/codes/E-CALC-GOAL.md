# E-CALC-GOAL: The chain proves something other than the goal

A `calc` proves the relation its last line ends at, and here that isn't what the goal asks for, so the error names the side that differs: a slip in the last line rather than a broken step. End the chain at the goal's other side, or state the claim the chain actually proves.

```sw broken
theorem bad (a: Nat) (b: Nat) (c: Nat) (d: Nat) (h1: a = b) (h2: b = c): a = d :=
  calc a
    _ = b := h1
    _ = c := h2
```

```sw fixed
theorem good (a: Nat) (b: Nat) (c: Nat) (h1: a = b) (h2: b = c): a = c :=
  calc a
    _ = b := h1
    _ = c := h2
```
