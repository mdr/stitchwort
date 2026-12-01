# E-ARITY: Wrong number of patterns or arguments

An arm of a definition written by cases has a different number of patterns from the number of arguments the type takes after the colon, or a constructor pattern or call is given the wrong number of arguments.

```sw broken
def f: Nat → Nat
  | a, b => a
```

```sw fixed
def f: Nat → Nat
  | a => a
```
