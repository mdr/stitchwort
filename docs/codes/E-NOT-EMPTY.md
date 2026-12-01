# E-NOT-EMPTY: An absurd pattern for a type that has values

The pattern `()` says the argument can't exist. It is only accepted for a type with no values.

```sw broken
def wrong: Nat → Nat
  | ()
```

```sw fixed
def wrong: Nat → Nat
  | n => n
```
