# E-RECORD-FIELD: A record literal leaves out or repeats a field

A record literal must give every field of the type exactly once (fields with a default may be left out).

```sw broken
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1 }
```

```sw fixed
type Pt = { x: Nat, y: Nat }

def p: Pt := { x = 1, y = 2 }
```
