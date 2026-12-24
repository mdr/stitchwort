# E-TYPE-MISMATCH: Types don't match

The expression has a type different from the one the context expects. The message shows both. Change the expression, or the type it is checked against.

```sw broken
def x: Nat := "hi"
```

```sw fixed
def x: Text := "hi"
```

`J` says it "can't tell what equation its last argument proves" when that argument's type is still open: an equation made of number literals (`(byComputing: 0.5 = 0.5)`) has no type until the rest of the declaration says one, but `J` needs it at once. Write the type on a literal, `(0.5: Float)`. `examples/reject/j-equation-mixed-types.sw` is the case.

A method that performs an ability isn't run when a constructor stands before the dot: `NoSuchTool.refuse` is left as the computation, `{Fail} _`. Write the call in full, `Refusal.refuse NoSuchTool`. `examples/reject/method-on-a-constructor.sw` is the case.
