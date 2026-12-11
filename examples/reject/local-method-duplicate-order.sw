-- expect-error: E-DUPLICATE
-- Arms are checked out of source order, but the label "first defined here"
-- is on the earlier definition in the file, the `True` arm's.

type Shape = { name: Nat }

def pick (b: Bool) (shape: Shape): Nat := match b with
  | True =>
    def g (n: Nat): Nat := n
    g shape.name
  | False =>
    def g (n: Nat): Nat := n + 1
    g shape.name
