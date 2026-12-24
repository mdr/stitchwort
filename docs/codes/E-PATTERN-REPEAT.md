# E-PATTERN-REPEAT: A name is written twice where it can't compare

In a `match` arm, a definition's arm, a clause lambda or a `some p in xs`
generator, a name written twice matches only when the parts are equal
(docs/proposals/equality-patterns.md). Where a pattern can't fail, there is
nothing to compare against, and the second name would only hide the first:
one `let` or `for` pattern (without `some`), one lambda's parameters or
pattern, one `match induct` case's binders, or one handler clause that takes
its argument apart (`| op (a, b), k`, where `k` counts too). Give each its own name, or
use `match` to say what happens when they differ. For now a repeat is also
refused in an arm whose condition is named (`if h: c`: write the equation
into the named condition, `if h: a = a2 ∧ c`), in an absurd arm (`| p, ()`,
which has no body to test), and inside one alternative of an or-pattern. A
name bound outside the arm, such as a parameter, isn't counted: the arm's
binding hides it (`L-SHADOW`).

```sw broken
def sum (pair: (Nat, Nat)): Nat :=
  let (a, a) := pair
  a + a
```

```sw fixed
def sum (pair: (Nat, Nat)): Nat :=
  let (a, b) := pair
  a + b
```
