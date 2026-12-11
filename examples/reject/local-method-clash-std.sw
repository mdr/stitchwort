-- expect-error: E-EXTENSION-CLASH
-- A local method on a library type can't share a name with the library's
-- own: `List` has a `length` (docs/proposals/local-methods.md, D4041).

def lengths (k: Nat) (xs: List Nat): Nat :=
  def List.length (ys: List Nat): Nat := k
  xs.length
