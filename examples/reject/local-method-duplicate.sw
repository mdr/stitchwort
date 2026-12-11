-- expect-error: E-DUPLICATE
-- Two local methods of the same name in one definition, here in two arms,
-- are a duplicate, as for any local definition: their names must be
-- different within the whole definition (docs/proposals/local-methods.md).

type Shape = { name: Nat, ends: List Nat }

def pick (k: Nat) (b: Bool) (shape: Shape): Nat := match b with
  | True =>
    def Shape.score (s: Shape): Nat := k + s.name
    shape.score
  | False =>
    def Shape.score (s: Shape): Nat := k
    shape.score
