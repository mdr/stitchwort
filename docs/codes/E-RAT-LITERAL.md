# E-RAT-LITERAL: A decimal past the compiler's limit for exact decimals

A decimal at `Rat` is built exactly while compiling, so `1e99999999` would need a number with a hundred million digits. The compiler refuses a literal whose exponent is over 100,000 rather than spend that time and memory. This is a limit on the literal as written, not on `Rat` values: a `Rat` computed at run time can be larger. Write a `Float` if an approximation is fine, or a smaller exponent.

```sw broken
import Std (Rat)

def huge: Rat := 1e99999999
```

```sw fixed
import Std (Float)

def huge: Float := 1e300
```
