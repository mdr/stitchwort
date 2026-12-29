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

Or handle it in the function, so that the ability doesn't reach the caller. For an ability of the library that a program can perform by itself, a note names a function that does: `State.run init (() => …)` for `State`, `IO.simulate input (() => …)` for `IO`, which takes the input as a list and gives what was printed.

In a test there's no type to add the ability to. A test may perform `Fail` and `Abort`: if it fails or gives up, the test fails with the message. Any other ability is handled in the test, and what the handler gives is compared: `test "counts" := State.eval 0 (() => count xs) == 3`, `test "greets" := (IO.simulate ["Ada"] greet).fst == ["Hello, Ada!"]`.

A lambda passed to a parameter whose type has a closed row, `(body: () → {Db db, Throw r} a)`, may perform the abilities of that row and no others, whatever the enclosing function may perform, so adding the ability to the enclosing function's type doesn't help. The error's note names the row, with its abilities' arguments as the parameter's type has them (the abilities may come in another order than written). Perform the other ability before or after the call, or have the lambda return what to do. A local helper inside the lambda with a type of its own is refused by its own row, and gets the usual advice.

A `let` runs the call it is given, also a method called on a constructor (`let c := NoSuchTool.refuse`), so naming a call there doesn't keep it for a handler below. Where the call performs `Fail`, a note says so: write the call inside the handler, `Fail.toResult (() => NoSuchTool.refuse)`. `examples/reject/method-on-a-constructor-in-let.sw` is the case.
