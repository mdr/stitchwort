# E-AUTO-FALSE: An auto argument that is false

The statement of an `auto` argument was decided and found false, so no proof exists.

```sw broken
def need: [auto ok: 1 = 2] → Nat := 0

def use: Nat := need
```

```sw fixed
def need: [auto ok: 1 = 1] → Nat := 0

def use: Nat := need
```
