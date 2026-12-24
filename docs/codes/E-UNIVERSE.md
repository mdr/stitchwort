# E-UNIVERSE: Universe mismatch

Types live in universes (`Type`, `Type 1`, and so on), and a type can't live in the universe it is itself part of: `Type` has type `Type 1`, not `Type`. The same code covers a field or an index too large for its data type, and a proposition where a type of data is wanted: `Prop` and `Type` are separate universes, so `Option (1 = 1)` is refused, as is a proof passed to a function over `[a: Type]` (`myId h` makes `a` the proposition), which the error names at the call. `Void.absurd h` and `Empty.absurd stopped` are that case in a proof, since `absurd` gives a value of a type of data: the error says to write `h.impossible` (`Void.impossible`, `Empty.impossible`), the same step for a proposition.

```sw broken
def t: Type := Type
```

```sw fixed
def t: Type 1 := Type
```
