-- A value that an outer variable is applied to, named in the local
-- definition's own brackets (reject/local-outer-value-argument.sw).
def outer (p: Nat → Type) (x: p 0): p 0 :=
  def go [n: Nat] (y: p n): p n := y
  go x

def generic [a: Type] (first: a) (p: a → Type) (x: p first): p first :=
  def go [y: a] (z: p y): p y := z
  go x
