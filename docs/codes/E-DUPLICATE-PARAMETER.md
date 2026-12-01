# E-DUPLICATE-PARAMETER: A parameter name used twice

A definition's header parameters and its implicit and auto parameters after the colon are all in scope together, so they need different names. Rename one; explicit parameters after the colon are local to the type and may repeat a header's name.

```sw broken
def f (x: Nat) [x: Nat]: Nat := x + x
```

```sw fixed
def f (x: Nat) [y: Nat]: Nat := x + y
```
