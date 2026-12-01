# E-REWRITE-NO-GOAL: A `rewrite` with nothing to prove

`rewrite p` looks for the rule's left side in the goal it is checked against, so it needs one: a `let` whose type isn't written has no goal to look in, and a `rewrite` on a line of its own above a block's result is a statement, which has none either. Ascribe the result (`(rewrite p then t: a = b)`), chain the result onto it (`rewrite p then …`), or rewrite a fact's type instead with `rewrite p at t`.

```sw broken
theorem bad (a: Nat) (b: Nat) (h: a = b): a + 1 = b + 1 :=
  let p := rewrite h
  p
```

```sw fixed
theorem good (a: Nat) (b: Nat) (h: a = b): a + 1 = b + 1 :=
  rewrite h
```
