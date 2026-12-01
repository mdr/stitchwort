# E-REWRITE-RULE: A `rewrite` whose rule isn't an equation

A rule is the proof of an equation, because `rewrite` replaces the equation's left side by its right side. A conjunction, a membership, a hypothesis of some other proposition, or an `↔` is refused where the rule is written; an `↔` gets its own note, since one direction's proof is what you want. Arguments left off the rule's end are filled in, but what it proves then must still be an equation.

```sw broken
theorem bad (p: Prop) (h: p) (n: Nat): n = n :=
  rewrite h
```

```sw fixed
theorem good (n: Nat) (m: Nat) (h: n = m): n + 1 = m + 1 :=
  rewrite h
```
