import Std (Nat)

type T (p: Prop) (h: p): Nat → Type =
  | Mk (h2: p): T p h2 0

def use (p: Prop) (h: p) (k: p): T p h 0 := Mk k
