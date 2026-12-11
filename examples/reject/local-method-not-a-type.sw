-- expect-error: E-LOCAL-DEFINITION
-- A local definition's qualifier names the type whose values its dot calls
-- are on; `Geometry` isn't a type, so no dot call could find it
-- (docs/proposals/local-methods.md).

type Shape = { name: Nat, ends: List Nat }

def big (k: Nat) (shape: Shape): Bool :=
  def Geometry.big (s: Shape): Bool := k < s.name
  Geometry.big shape
