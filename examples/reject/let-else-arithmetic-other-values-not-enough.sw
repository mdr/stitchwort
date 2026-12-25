-- expect-error: E-ARITHMETIC
-- Below `let True := n < 5 else …`, a goal that doesn't follow with `n < 5`
-- either: the error says that it was tried, not to name it (SW-8445).
def upTo3 (n: Nat) (low: n ≤ 3): Nat := n

def viaTrue (n: Nat): Nat :=
  let True := n < 5 else 0
  upTo3 n arithmetic
