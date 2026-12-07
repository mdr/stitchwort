# L-REWRITE-JOIN: Two `rewrite` steps that are one

A warning: `rewrite a then rewrite b` is the single step `rewrite a, b`. `lint --fix=rewrite-join` joins them, which is the same term, so no hash moves.

```sw broken
theorem chained ∀ (a b c: Nat) (h: a = b) (g: b = c): a + 1 = c + 1 := rewrite h then rewrite g
```

```sw fixed
theorem chained ∀ (a b c: Nat) (h: a = b) (g: b = c): a + 1 = c + 1 := rewrite h, g
```
