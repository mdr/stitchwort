-- expect-error: E-ARITHMETIC
-- `match a <= b` gives each arm the fact, its equation named or not. The
-- `False` arm is false, and says that it was tried with the fact (SW-1478,
-- SW-8445).
theorem back (a b: Nat): b - (b - a) = a := match a <= b with
  | True => arithmetic
  | False => arithmetic
