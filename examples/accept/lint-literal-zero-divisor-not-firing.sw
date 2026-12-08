-- `literal-zero-divisor` fires only on a written zero divisor, and not in a
-- test. A divisor that is a variable, or another numeral, is left alone.
import Std (Float)

def zero: Nat := 0

def divided (n: Nat): Nat := n / zero

def byTwo (n: Nat): Nat := n / 2

def byOne (n: Nat): Nat := n % 1

def half (x: Float): Float := x / 0.5

-- A test may pin the total-division rule on purpose, and can't take an
-- `@[allow]`, so the lint stays quiet there.
test "dividing by 0" := 7 / 0 == 0 ∧ 7 % 0 == 7
