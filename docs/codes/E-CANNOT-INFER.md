# E-CANNOT-INFER: Needs a type annotation

The elaborator can't tell the type of something from how it is used, for example a lambda parameter that nothing constrains. Write the type.

```sw broken
test "unused" :=
  let same := x => x
  True
```

```sw fixed
test "unused" :=
  let same := (x: Nat) => x
  True
```
