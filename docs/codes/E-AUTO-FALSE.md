# E-AUTO-FALSE: An auto argument that is false

The statement of an `auto` argument was decided and found false, so no proof exists.

The error is marked at the argument that the condition is about, where its type mentions one of the function's explicit parameters and the call writes that argument. Otherwise, as for `low ≤ high`, it is marked at the whole call.

A note says what each side of a false equation computed to, cut to a line. A list of texts, which is how a check written as `faults = []` says what is wrong, is shown one text to a line instead: the first twelve, each up to 1,000 characters, until they come to 4,000 in all, and a count of the rest. A theorem's error also says the statement is false and shows its two sides; the list is then shown there, under its side, and not a second time.

```sw broken
def need: [auto ok: 1 = 2] → Nat := 0

def use: Nat := need
```

```sw fixed
def need: [auto ok: 1 = 1] → Nat := 0

def use: Nat := need
```
