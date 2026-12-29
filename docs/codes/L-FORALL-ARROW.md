# L-FORALL-ARROW: A statement about every `x` written with an arrow

A warning: in a statement, `(x: T) -> P` says that `P` holds for every `x`, the same as `∀ (x: T) => P`, and the binder reads as the quantifier it is. `lint --fix=forall-arrow` writes the `∀` form, which is the same term, so no hash moves.

```sw broken
theorem addZero ∀ (m: Nat): (n: Nat) -> n + 0 = n := n => byComputing
```

```sw fixed
theorem addZero ∀ (m n: Nat): n + 0 = n := byComputing
```
