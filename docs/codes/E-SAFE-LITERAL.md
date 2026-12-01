# E-SAFE-LITERAL: A numeral too large for `SafeNat` or `SafeInt`

A numeral in a `SafeNat` or `SafeInt` slot must be within `2^53 - 1` of zero, the range a JavaScript `number` holds exactly, since those types exist to cross to JavaScript and back without losing precision. A larger numeral is refused where it stands, with the range in the label. Use `Nat` or `Int` for larger numbers.

```sw broken
import Std (SafeNat)

def tooLarge: SafeNat := 9007199254740992
```

```sw fixed
import Std (SafeNat)

def largest: SafeNat := 9007199254740991
```
