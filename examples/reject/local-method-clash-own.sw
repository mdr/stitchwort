-- expect-error: E-EXTENSION-CLASH
-- A local method can't share a name with one its type already has: `Shape`
-- has its own `size`, so `shape.size` would mean two things in one file
-- (docs/proposals/local-methods.md, D4041).

type Shape = { name: Nat, ends: List Nat }

def Shape.size (shape: Shape): Nat := shape.ends.length

def sized (k: Nat) (shape: Shape): Nat :=
  def Shape.size (s: Shape): Nat := k + s.ends.length
  shape.size
