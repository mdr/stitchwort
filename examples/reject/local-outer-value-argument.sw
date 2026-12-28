-- expect-error: E-UNKNOWN-NAME
-- A value that an outer variable is applied to must be named: `n` could be a
-- misspelling (SW-8981).
def outer (p: Nat → Type) (x: p 0): p 0 :=
  def go (y: p n): p n := y
  go x
