# E-UNKNOWN-FIELD: No such field or function

What is before the dot is known, and has nothing of the name after it: a value, a type or a namespace in a dotted name (`point.z`, `List.lenght`), or a record in a literal or an update that names a field its type doesn't have. The message lists the nearest names, or says what to import where another namespace adds the function. If the part before the dot isn't known either, the error is [E-UNKNOWN-NAME](E-UNKNOWN-NAME.md).

```sw broken
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1, y = 2, z = 3 }
```

```sw fixed
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1, y = 2 }
```
