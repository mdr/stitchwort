# L-LITERAL-DIVISION: A division of two whole numerals that rounds down

A warning: `1 / 2` of two whole numerals with nothing saying the type is `Nat`'s division, which rounds down, so it is `0`, not a half. Say which division is meant: `(1 / 2: Rat)` for the exact fraction (or write `0.5` where a `Float` or `Rat` is expected), or `(1 / 2: Nat)` to say the rounding is intended. The lint fires only when the divisor doesn't divide the dividend, so `6 / 3` is left alone, and only when nothing fixes the type: `(7 / 2: Nat)`, a `Nat` result or parameter, and `7 / n` with a variable are all explicit.

```sw broken
test "a half" := 1 / 2 == 0
```

```sw fixed
import Std (Rat)

test "a half" := (1 / 2: Rat) == 0.5
```
