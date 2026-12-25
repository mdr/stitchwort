# E-UNSOLVED: An implicit argument couldn't be worked out

A function has an implicit argument (a type, say) and nothing in the call fixes it. Annotate the expression, or pass the argument by name.

```sw broken
def n: Nat := [].length
```

```sw fixed
def n: Nat := ([]: List Nat).length
```

A `_` in what a named `match` is on, `match found: look rows _ n with`, stands for what the one call of `look` in the goal that fits has there. Where two different calls fit, or none does, write the argument out.
