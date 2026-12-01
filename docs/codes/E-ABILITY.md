# E-ABILITY: An operation where its ability isn't allowed

An operation of an ability is performed in a function whose type doesn't list that ability. Add it to the result type's row, `{State} Nat`.

```sw broken
ability State where
  get: () → {State} Nat

def bad (n: Nat): Nat := get() + n
```

```sw fixed
ability State where
  get: () → {State} Nat

def bad (n: Nat): {State} Nat := get() + n
```
