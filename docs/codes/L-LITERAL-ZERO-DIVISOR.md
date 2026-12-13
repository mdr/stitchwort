# L-LITERAL-ZERO-DIVISOR: A divisor written as zero

A warning: `/` and `%` are total, so a written zero divisor gives a value rather than an error, which is rarely what was meant. Division by zero gives `0` on `Nat`, `Int` and `Rat`, and an infinity (or the NaN for `0 / 0`) on `Float`; `% 0` gives the dividend on `Nat` and `Int`, and the NaN on `Float`. Check the divisor, or guard the division with a proof that it isn't zero.  It does not fire inside a `test`, which cannot take an `@[allow]` and may pin the total-division rule on purpose (`test "dividing by 0" := 7 / 0 == 0`), nor in a theorem, a `Prop`-valued definition or a proof term inside a program: they state what the total rule gives, and nothing there computes a value from it (`theorem Nat.divZero ∀ (n: Nat): n / 0 = 0`).

```sw broken
def quotient (n: Nat): Nat := n / 0

def remainder (n: Nat): Nat := n % 0
```

```sw fixed
def quotient (n: Nat) (d: Nat) (positive: 0 < d): Nat := n / d

def remainder (n: Nat) (d: Nat) (positive: 0 < d): Nat := n % d
```
