# E-TYPE-MISMATCH: Types don't match

The expression has a type different from the one the context expects. The message shows both. Change the expression, or the type it is checked against.

```sw broken
def x: Nat := "hi"
```

```sw fixed
def x: Text := "hi"
```
