-- A constructor's result names the type's own parameters. For a parameter
-- that is a proof, any proof of its proposition is that parameter: `T p h2`
-- is `T p h`, since two proofs of `p` are equal.
import Std (Nat)

type T (p: Prop) (h: p): Nat → Type =
  | Mk (h2: p): T p h2 0

def use (p: Prop) (h: p) (k: p): T p h 0 := Mk k
