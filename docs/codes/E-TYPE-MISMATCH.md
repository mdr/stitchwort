# E-TYPE-MISMATCH: Types don't match

The expression has a type different from the one the context expects. The message shows both. Change the expression, or the type it is checked against.

```sw broken
def x: Nat := "hi"
```

```sw fixed
def x: Text := "hi"
```

`J` says it "can't tell what equation its last argument proves" when that argument's type is still open: an equation made of number literals (`(byComputing: 0.5 = 0.5)`) has no type until the rest of the declaration says one, but `J` needs it at once. Write the type on a literal, `(0.5: Float)`. `examples/reject/j-equation-mixed-types.sw` is the case.

A function written where no type is expected yet, as a constructor's argument, says "the type of `x` isn't known here": its parameters take their types from the type expected of it, and there is none. Write them, `(x: Nat) => x + 1`. `examples/reject/lambda-unknown-type-constructor-argument.sw` is the case. (Passed to a function, or as an item of a list, such a lambda is inferred instead, and what comes later settles its types.)

A value whose type nothing says, used where one is expected (`let f := x => _`, then `f 1`), has "the type of this isn't known", and a `byComputing` with nothing to prove "what `byComputing` is to prove isn't known here". Write the type where the second label points, or the equation, `(byComputing: a = b)`. `examples/reject/type-of-hole-in-let-unknown.sw` and `examples/reject/by-computing-type-unknown.sw` are the cases.

"Two things are to be shown here" when the expected type stands for `P ∧ Q` and only one of them was given: a definition's name doesn't say that it asks for two. Write a pair, with a hole for the proof still to find, `(before, ?)`: its goal is what is left. `examples/reject/proof-of-one-part.sw` is the case.

A section such as `.weight` is a field, a `FieldOf Item Nat`, only where a `FieldOf` is already expected; anywhere else it is the function that reads the field. Where the two meet, as when a function of any type is given the section first and a field after it, write the field's type with it, `(.weight: FieldOf Item Nat)`. `examples/reject/lambda-unknown-type-section-as-field.sw` is the case.

A method that performs an ability isn't run when a constructor stands before the dot: `NoSuchTool.refuse` is left as the computation, `{Fail} _`. Write the call in full, `Refusal.refuse NoSuchTool`. `examples/reject/method-on-a-constructor.sw` is the case.

"This call of `f` leaves out `x`" when a parameter in the middle of a call isn't given, so the argument after it stands in its place: given an unknown for `x`, the call fits. Give `x` before that argument, or by name, `(x := …)`. An argument that is wrong wherever it stands, and two that are swapped, are still said to have the wrong type. `examples/reject/call-leaves-out-parameter.sw` is the case.

An argument of the wrong type may fit another way to make the same thing (a function beside the called one, in the namespace of the type both return, with the same other parameters), and a note then names it: `Route.on Get (Path.from "total") …` gives a path with no holes to a route that reads them, and the note says "`Route.fixed` takes a `Http.FixedPath` as this argument". A function that also takes a value of the type it returns (`Int.mul`, `Text.append`) gets no such note: the functions beside it are other operations, not other ways to make the value. `examples/reject/argument-fits-sibling.sw` is the case.

Two sides that would print the same are printed with what they hide. Arguments the compiler fills in are shown in `[brackets]`. A computation moved to a row with the same abilities in another order is shown as `(c as {…})`, the row it was moved to: a written row is sorted, `{A | e}` keeps `A` first, and a computation that can't run yet isn't equal to itself moved to another order and back. So a lemma about a handler declared in `{Throw ApiError, Fail, State Nat}` doesn't fit the goal of its route under `Http.Routes.everyRespond`, where the handler has been moved three times. Prove the route's goal in place, deciding what the handler decides. `examples/reject/moved-rows-print-alike.sw` is the case, and `docs/guide/examples/counting-rule.sw` the proof that checks.
