# E-ARITHMETIC: `arithmetic` couldn't prove the goal

`arithmetic` proves `≤`, `<` and `=` claims by linear arithmetic over `Nat` and `Int`, and this goal is outside what it can reach: a claim that is false, a goal that isn't linear arithmetic, or a search too large for it to finish. Add the fact it needs as a hypothesis, or take the goal apart with `cases` or `match` first. In the library's own core (`std/core`) `arithmetic` can't be used at all, since the lemmas its proofs are made of are checked after it.

```sw broken
theorem bad (a: Nat): a + 1 ≤ a := arithmetic
```

```sw fixed
theorem good (a: Nat): a ≤ a + 1 := arithmetic
```
