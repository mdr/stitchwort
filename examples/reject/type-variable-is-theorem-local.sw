-- expect-error: E-NOT-A-TYPE
-- In a local definition's type too, `a` means the theorem.

theorem a: 1 + 1 = 2 := byComputing

def keep (n: Nat): Nat :=
  def same (x: a): a := x
  same n
