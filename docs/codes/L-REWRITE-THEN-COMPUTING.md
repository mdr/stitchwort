# L-REWRITE-THEN-COMPUTING: A `then byComputing` after a `rewrite` that already closed the goal

A warning: `rewrite … then byComputing` adds a closer to a goal the `rewrite` has already closed. `lint --fix=rewrite-then-computing` drops the `then byComputing`, which is the same term, so no hash moves.

```sw broken
theorem closed ∀ (a b: Nat) (h: a = b): a + 1 = b + 1 := rewrite h then byComputing
```

```sw fixed
theorem closed ∀ (a b: Nat) (h: a = b): a + 1 = b + 1 := rewrite h
```
