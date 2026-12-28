-- In a local definition's signature, a variable of the outer definition takes
-- its type arguments along: `f b` binds `b`, as it does in a signature that
-- binds `f` itself. A name in scope is that one (SW-8981).
def outer (f: Type → Type) (x: f Nat): f Nat :=
  def go (y: f b): f b := y
  go x

def twice [a: Type] (f: Type → Type) (x: f a) (g: f Nat): f Nat :=
  def keep (y: f a): f a := y
  def other (z: f c) (w: f a): f c := z
  other g (keep x)

def pairs (g: Type → Type → Type) (x: g Nat Bool) (y: g Bool Nat): g Nat Bool :=
  def first (l: g a b) (r: g b a): g a b := l
  first x y

-- The outer variable may itself be a leading implicit parameter.
def implied [f: Type → Type] (x: f Nat): f Nat :=
  def go (y: f b): f b := y
  go x
