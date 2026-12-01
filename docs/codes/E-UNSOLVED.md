# E-UNSOLVED: An implicit argument couldn't be worked out

A function has an implicit argument (a type, say) and nothing in the call fixes it. Annotate the expression, or pass the argument by name.

```sw broken
def n: Nat := [].length
```

```sw fixed
def n: Nat := ([]: List Nat).length
```
