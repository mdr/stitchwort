-- expect-warning: L-LITERAL-ZERO-DIVISOR
-- `/` and `%` are total, so a zero divisor gives a value rather than an
-- error: 0 and the dividend on `Nat` and `Int`, 0 on `Rat`, and an infinity
-- or the NaN on `Float`. The lint `literal-zero-divisor` says so.
import Std (Float, Int, Rat)

def quotient (n: Nat): Nat := n / 0

def remainder (n: Nat): Nat := n % 0

def intQuotient (n: Int): Int := n / 0

def ratQuotient (x: Rat): Rat := x / 0

def floatQuotient (x: Float): Float := x / 0.0

def floatRemainder (x: Float): Float := x % 0.0
