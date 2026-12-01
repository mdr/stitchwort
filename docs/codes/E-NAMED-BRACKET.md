# E-NAMED-BRACKET: A named argument in the wrong brackets

Round brackets name an explicit parameter and square brackets an implicit or `auto` one, as in declarations. This error says which kind the parameter is and which brackets to write.

```sw broken
def pick [count: Nat] (x: Nat): Nat := x + count

def roundForImplicit: Nat := pick (count := 2) 1
```

```sw fixed
def pick [count: Nat] (x: Nat): Nat := x + count

def roundForImplicit: Nat := pick [count := 2] 1
```
