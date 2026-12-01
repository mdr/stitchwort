# E-HANDLER: A handler missing a clause

A `handle` that removes an ability needs a clause for every operation of it, and a `return` clause.

```sw broken
ability State where
  get: () → {State} Nat
  put: Nat → {State} ()

def onlyGet (prog: () → {State | e} a): {e} a :=
  handle prog() with
    | return x   => x
    | get u, k => k 0
```

```sw fixed
ability State where
  get: () → {State} Nat
  put: Nat → {State} ()

def onlyGet (prog: () → {State | e} a): {e} a :=
  handle prog() with
    | return x   => x
    | get u, k => k 0
    | put n, k => k ()
```
