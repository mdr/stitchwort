# L-FORALL-ARROW: A statement's arrow between propositions

A warning: in a statement, `A -> B` between two propositions says the same as `∀ _: A, B`, and the binder reads as the quantifier it is. `lint --fix=forall-arrow` writes the `∀` form, which is the same term, so no hash moves.

```sw broken
theorem addZero ∀ (m: Nat): (n: Nat) -> n + 0 = n := n => byComputing
```

```sw fixed
theorem addZero ∀ (m n: Nat): n + 0 = n := byComputing
```
