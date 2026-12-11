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

In a test there's no type to add the ability to. A test may perform `Fail` and `Abort`: if it fails or gives up, the test fails with the message. Any other ability is handled in the test, and what the handler gives is compared: `test "counts" := State.eval 0 (() => count xs) == 3`, `test "greets" := (IO.simulate ["Ada"] greet).fst == ["Hello, Ada!"]`.
