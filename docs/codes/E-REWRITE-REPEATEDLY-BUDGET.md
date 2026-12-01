# E-REWRITE-REPEATEDLY-BUDGET: `rewrite repeatedly` went round too many times

`rewrite repeatedly` makes at most 500 rewrites; a set that reaches the limit is almost always going round a cycle, so the message lists the last rules applied and, when the trail repeats, the period of the cycle. A single rule whose right side holds an instance of its left side is refused where it is listed (`E-REWRITE-REPEATEDLY-RULE`), so a cycle here takes two or more rules undoing each other. Use `rewrite` once with the arguments you mean, or a set of rules that makes the goal smaller.

```sw broken
theorem bad ∀ (a b: Nat) (there: a = b) (back: b = a): a + 1 = b + 1 := rewrite repeatedly [there, back]
```

```sw fixed
theorem good ∀ (a b: Nat) (there: a = b): a + 1 = b + 1 := rewrite repeatedly [there]
```
