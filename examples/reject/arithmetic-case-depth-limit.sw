-- expect-error: E-ARITHMETIC
-- Seven `≠` facts that each really branch (`x < y` or `y < x`, neither
-- ruled out) are past the six levels `arithmetic` splits. It says that the
-- limit was reached, and shows no model: the one it stopped at breaks a
-- listed fact.
import Std (Nat)

theorem branches ∀ (x0 y0: Nat)
    (h0: x0 ≠ y0) (x1 y1: Nat)
    (h1: x1 ≠ y1) (x2 y2: Nat)
    (h2: x2 ≠ y2) (x3 y3: Nat)
    (h3: x3 ≠ y3) (x4 y4: Nat)
    (h4: x4 ≠ y4) (x5 y5: Nat)
    (h5: x5 ≠ y5) (x6 y6: Nat)
    (h6: x6 ≠ y6):
    7 ≤ x0 + y0 + x1 + y1 + x2 + y2 + x3 + y3 + x4 + y4 + x5 + y5 + x6 + y6 :=
  arithmetic
