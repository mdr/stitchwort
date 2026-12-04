# E-PATTERN-REPEAT: A name is written twice in one pattern

A name may be bound only once in one arm's patterns, one `let` or `for`
pattern, one lambda's parameters, or one `match induct` case's binders: the
second would hide the first. Where a pattern can't fail (`let`, a lambda, a
`for` without `some`) this is permanent. In an arm a repeat will mean "these
parts are equal" (docs/proposals/equality-patterns.md); for now it is refused
too, and the comparison is a condition: `| Exactly c, Exactly c2 if c = c2 =>
…`. A name bound outside the arm, such as a parameter, isn't counted: the
arm's binding hides it (`L-SHADOW`).

```sw broken
def same: (Nat, Nat) → Bool
  | (a, a) => True
  | _ => False
```

```sw fixed
def same: (Nat, Nat) → Bool
  | (a, b) if a = b => True
  | _ => False
```
