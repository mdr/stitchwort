-- expect-error: E-AMBIGUOUS
-- A local method's qualifier that names two things is ambiguous, as any
-- other name that could mean two things, not "must be a type".

type Shape: Type =
  | Square (side: Nat)

type Tile: Type =
  | Square (colour: Nat)

def go (k: Nat): Nat :=
  def Square.f (n: Nat): Nat := n + k
  k
