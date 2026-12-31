-- `algebra` does a truncated subtraction whose left side is its right side
-- plus something: `(a + b) - a` is `b`. A `rewrite` makes them of a `let`:
-- with `let k := q - h` and `e: q = h + k`, `rewrite e` reaches the `q` in
-- `k`'s value too (SW-5244).
import Std (Nat)

theorem letRewritten ∀ (q h w: Nat) (below: h ≤ q): q * w = h * w + (q - h) * w :=
  let k := q - h
  let e: q = h + k := arithmetic
  let expand: q * w = h * w + k * w := rewrite e then algebra
  expand

theorem letSquared ∀ (q h: Nat) (below: h ≤ q): q * q = h * h + 2 * h * (q - h) + (q - h) * (q - h) :=
  let k := q - h
  let e: q = h + k := arithmetic
  let expand: q * q = h * h + 2 * h * k + k * k := rewrite e then algebra
  expand

theorem written ∀ (a b c: Nat): (a + b - a) * c = b * c := algebra

theorem products ∀ (a b c: Nat): (a * b + 3 * c - a * b) * c = 3 * c * c := algebra

theorem nested ∀ (a b c: Nat): (a + (b + c - b) - a) * c = c * c := algebra

theorem withFact ∀ (a b c d: Nat) (e: d = c + 1): (a + b - a) * d = b * c + b := algebra [b * e]

theorem two ∀ (a b c: Nat): (a + b - a) * (c + b - b) = c * b := algebra
