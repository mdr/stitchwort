# E-OR-PATTERN-BINDS: An or-pattern binds a name in only some alternatives

In `p | q`, each alternative must bind the same names, since the arm's body can't tell which one matched.

```sw broken
def f: Option Nat → Nat
  | Some x | None => 1
```

```sw fixed
def f: Option Nat → Nat
  | Some _ | None => 1
```
