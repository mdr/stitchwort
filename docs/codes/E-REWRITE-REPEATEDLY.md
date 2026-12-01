# E-REWRITE-REPEATEDLY: The rules stopped with the goal left open

`rewrite repeatedly` applies its rules wherever they fit until none does, then tries to close the goal by computing. When the rules stop and what is left isn't closed, the message shows the remaining goal, where the two sides first differ, and which rules never matched; a rule set's rules are looked for only where the goal shows them, not in what it computes to. Close the rest with `then (t: P)`, see it with `then ?`, or add the rule that takes the goal the rest of the way.

```sw broken
theorem bad ∀ (n m: Nat) (h: n = m): n + 1 = m + 2 := rewrite repeatedly [h]
```

```sw fixed
theorem good ∀ (n m: Nat) (h: n = m): n + 1 = m + 1 := rewrite repeatedly [h]
```
