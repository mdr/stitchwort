# L-NUMERAL-WRAPS: A numeral at `Mod n` at or past n

A hint: where a `Mod n` is expected, a numeral `k` is the ring's `ofNat k`, the number k wrapped into 0 to n - 1, so `(150: Mod 100)` is `50`. A numeral at or past a known `n` is almost always a slip (the wrong modulus, or a value meant for another type), so the hint names the value it wraps to. Write that value, or `Mod.ofNat k` to say the wrap is meant. Numerals below `n`, and numerals at a `Mod n` whose `n` isn't a known number, are left alone. `-k` gets the hint the same way when `k` is at or past `n`.

```sw broken
import Std (Mod)

def hour: Mod 12 := 15
```

```sw fixed
import Std (Mod)

def hour: Mod 12 := 3
```
