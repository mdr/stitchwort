-- expect-error: E-ARITHMETIC
-- `match a <= b` gives each arm the fact only if it names its equation; unnamed,
-- `arithmetic` has no facts, and the note says to write `match h: a <= b`
-- (SW-1478).
theorem back (a b: Nat): b - (b - a) = a := match a <= b with
  | True => arithmetic
  | False => arithmetic
