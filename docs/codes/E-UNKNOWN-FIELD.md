# E-UNKNOWN-FIELD: A record has no such field

A record literal, an update or a field access names a field the type doesn't have. The message lists the nearest field names.

```sw broken
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1, y = 2, z = 3 }
```

```sw fixed
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1, y = 2 }
```
