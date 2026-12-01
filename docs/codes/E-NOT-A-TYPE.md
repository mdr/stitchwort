# E-NOT-A-TYPE: Expected a type

A position that needs a type (after a `:`) holds something else, such as a number.

```sw broken
def x: 5 := 1
```

```sw fixed
def x: Nat := 1
```
