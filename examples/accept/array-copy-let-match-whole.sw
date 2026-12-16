-- expect-warning: W-ARRAY-COPY
-- A `let`-bound constructor application matched, an array field changed,
-- and the whole value used afterwards: the value still holds the array, so
-- the push copies (`run --machine --profile` counts one copy). The `match`
-- is lifted to a helper, which is where the copy is found
-- (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Two = | MkTwo (l: Array Nat) (r: Array Nat)

def twoSize (t: Two): Nat := match t with | MkTwo a b => a.size + b.size

def grow (l r: Array Nat): Nat :=
  let o := MkTwo l r
  match o with | MkTwo x _ => (x.push 1).size + twoSize o

def main(): {IO} () := IO.print (if grow (Array.replicate 4 0) (Array.replicate 4 0) = 13 then "ok" else "wrong")
