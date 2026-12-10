-- expect-error: E-BIND-TYPE
-- `let p <- e` reads a value whose type has a `Monad` instance (SW-6436);
-- a program's own type without one is refused, and the note says how to
-- give it one.

type Box (a: Type) = { value: a }

def sum (x y: Box Nat): Box Nat :=
  let a <- x
  let b <- y
  { value = a + b }
