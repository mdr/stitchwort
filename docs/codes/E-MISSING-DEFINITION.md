# E-MISSING-DEFINITION: A header with no body

A `def` was written with a type but no body. Only the prelude's primitives have no body.

```sw broken
def f: Nat
```

```sw fixed
def f: Nat := 1
```
