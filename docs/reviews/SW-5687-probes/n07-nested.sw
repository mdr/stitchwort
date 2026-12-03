import Std (List)
type Rose = new (List Wrap2)
type Wrap2 = | MkW (r: Rose)
def depth: Wrap2 → Void
  | MkW (Rose kids) => depth (MkW (Rose kids))
