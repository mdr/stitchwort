-- expect-error: E-PARSE
-- A local method is usable only in its block: it can't be named from
-- outside its owner (docs/proposals/local-methods.md, D4043).

type Shape = { name: Nat, ends: List Nat }

def total (k: Nat) (shape: Shape): Nat :=
  def Shape.score (s: Shape): Nat := k + s.name
  shape.score

def outside (shape: Shape): Nat := total.Shape.score 1 shape
