# E-AUTO-STUCK: An auto argument that can't be decided at compile time

The statement of an `auto` argument depends on something unknown there, such as a disjunction that only says one side holds.

```sw broken
def nonzero (d: Nat) [auto ok: d ≠ 0]: Nat := d

def pickEither (b: Nat) (c: Nat): Nat :=
  if b != 0 || c != 0 then nonzero b else 0
```

```sw fixed
def nonzero (d: Nat) [auto ok: d ≠ 0]: Nat := d

def pickEither (b: Nat) (c: Nat): Nat :=
  if b != 0 then nonzero b else 0
```
