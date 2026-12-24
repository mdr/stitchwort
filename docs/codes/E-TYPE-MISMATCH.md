# E-TYPE-MISMATCH: Types don't match

The expression has a type different from the one the context expects. The message shows both. Change the expression, or the type it is checked against.

```sw broken
def x: Nat := "hi"
```

```sw fixed
def x: Text := "hi"
```

`J` says it "can't tell what equation its last argument proves" when that argument's type is still open: an equation made of number literals (`(byComputing: 0.5 = 0.5)`) has no type until the rest of the declaration says one, but `J` needs it at once. Write the type on a literal, `(0.5: Float)`. `examples/reject/j-equation-mixed-types.sw` is the case.

A function written where no type is expected yet, as an item of a list or a constructor's argument, says "the type of `x` isn't known here": its parameters take their types from the type expected of it, and there is none. Write them, `(x: Nat) => x + 1`. `examples/reject/lambda-unknown-type-list-item.sw` is the case. (Passed to a function, such a lambda is inferred instead, and what comes later settles its types.)

A method that performs an ability isn't run when a constructor stands before the dot: `NoSuchTool.refuse` is left as the computation, `{Fail} _`. Write the call in full, `Refusal.refuse NoSuchTool`. `examples/reject/method-on-a-constructor.sw` is the case.

An argument of the wrong type may fit another way to make the same thing (a function beside the called one, in the namespace of the type both return, with the same other parameters), and a note then names it: `Route.on Get (Path.from "total") …` gives a path with no holes to a route that reads them, and the note says "`Route.fixed` takes a `Http.FixedPath` as this argument". A function that also takes a value of the type it returns (`Int.mul`, `Text.append`) gets no such note: the functions beside it are other operations, not other ways to make the value. `examples/reject/argument-fits-sibling.sw` is the case.
