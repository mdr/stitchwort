-- expect-error: E-UNKNOWN-NAME
-- The outer variable's own type may be of a type variable: the note names it
-- (accept/local-outer-value-bound.sw).
def generic [a: Type] (first: a) (p: a → Type) (x: p first): p first :=
  def go (z: p y): p y := z
  go x
