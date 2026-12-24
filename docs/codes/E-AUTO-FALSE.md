# E-AUTO-FALSE: An auto argument that is false

The statement of an `auto` argument was decided and found false, so no proof exists.

A note says what each side of a false equation computed to, cut to a line. A list of texts, which is how a check written as `faults = []` says what is wrong, is shown one text to a line instead: the first twelve, each up to 1,000 characters, until they come to 4,000 in all, and a count of the rest.

```sw broken
def need: [auto ok: 1 = 2] → Nat := 0

def use: Nat := need
```

```sw fixed
def need: [auto ok: 1 = 1] → Nat := 0

def use: Nat := need
```
