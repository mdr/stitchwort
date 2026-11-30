-- expect-error: E-BIND-TYPE
-- `let p <- e` reads an `Option` or a `Result` (D3823); a list's elements
-- are a comprehension's, which the note points to.
def firstDoubled (xs: List Nat): Option Nat :=
  let x <- xs
  Some (x * 2)
