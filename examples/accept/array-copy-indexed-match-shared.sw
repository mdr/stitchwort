-- expect-warning: W-ARRAY-COPY
-- An indexed type matched, its array field changed, and an argument that the
-- type was built from used afterwards: `y` is `r`, so the push copies
-- (`run --machine --profile` counts one copy). The `match`es are lifted to
-- helpers, which is where the copy is found (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Vec2: Nat -> Type =
  | VNil: Vec2 0
  | VCons (arr: Array Nat) (rest: Vec2 n): Vec2 (Succ n)

def grow (l r: Array Nat): Nat :=
  let o := VCons l (VCons r VNil)
  match o with
    | VCons _ rest =>
      match rest with
        | VCons y _ => (y.push 1).size + r.size

def main(): {IO} () := IO.print (if grow (Array.replicate 4 0) (Array.replicate 4 0) = 9 then "ok" else "wrong")
