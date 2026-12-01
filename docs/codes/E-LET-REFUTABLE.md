# E-LET-REFUTABLE: A `let` or lambda pattern that can fail

A pattern in a `let`, or as a lambda's parameter, must match every value of its type. A number pattern matches only that number, and `Cons x _` doesn't match `Nil`, so the binding could fail. Use a `match` for the cases instead.

```sw broken
def zero (n: Nat): Nat :=
  let 0 := n
  1
```

```sw fixed
def oneIfZero (n: Nat): Nat :=
  match n with
    | 0 => 1
    | _ => n
```
