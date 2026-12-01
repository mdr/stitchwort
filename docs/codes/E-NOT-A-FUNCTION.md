# E-NOT-A-FUNCTION: This isn't a function

A value is applied to an argument but its type isn't a function type.

```sw broken
def x: Nat := 1 2
```

```sw fixed
def x: Nat := 1 + 2
```
