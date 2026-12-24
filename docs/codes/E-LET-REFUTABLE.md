# E-LET-REFUTABLE: A `let`, lambda or handler clause pattern that can fail

A pattern in a `let`, as a lambda's parameter, or as the argument of a handler's clause, must match every value of its type. A number pattern matches only that number, and `Cons x _` doesn't match `Nil`, so the binding could fail. On a line of a block, say what happens otherwise after `else`: `let p := e else x` gives `x` when `e` doesn't match (it is `match e with | p => <the lines below> | _ => x`). Or use a `match` for the cases. A handler's clause (`| ask p, resume => …`) answers every use of its operation: name the argument, and use `match` on it inside the clause.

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

```sw fixed
def oneIfZero (n: Nat): Nat :=
  let 0 := n else n
  1
```
