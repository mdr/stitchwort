# E-RAT-LITERAL: A decimal too large to build as a `Rat`

A decimal at `Rat` is exact, so `1e99999999` would need a whole number with a hundred million digits. A literal whose exponent takes it past 10^100,000 either way is refused where it stands, with its exponent in the note. Use a `Float` when an approximation is fine, or a smaller exponent.

```sw broken
import Std (Rat)

def huge: Rat := 1e99999999
```

```sw fixed
import Std (Float)

def huge: Float := 1e300
```
