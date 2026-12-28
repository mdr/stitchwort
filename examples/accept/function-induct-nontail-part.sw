-- `f.induct` where a `match` that isn't the definition's last step binds
-- what the call recurses on (SW-4298): `g s`, with `s` a part of `r`, which
-- is a part of `xs`. The hypothesis is under the `match`'s alternative, and
-- its proof splits `r` as the `match` does.
import Std (Eq, List, Nat)

def everyOther (xs: List Nat): Nat := match xs with
  | [a, ..r] =>
    1
      + (match r with
        | [] => 0
        | [c, ..s] => everyOther s)
  | [] => 0

theorem everyOtherFits ∀ (xs: List Nat): everyOther xs ≤ xs.length := match induct (everyOther xs) with
  | eq1 a r ih =>
    match r with
      | [] => arithmetic
      | [c, ..s] =>
        let below := ih c s byComputing
        arithmetic [below]
  | eq2 => arithmetic

-- Two constructors deep, with a type parameter and an argument that
-- changes from call to call.
def everyThird [a: Type] (count: Nat) (xs: List a): Nat := match xs with
  | [_, ..r] =>
    1
      + (match r with
        | [_, y, ..t] => everyThird (count + 1) t
        | _ => count)
  | [] => count

theorem everyThirdGrows ∀ [a: Type] (count: Nat) (xs: List a): count ≤ everyThird count xs :=
  match induct (everyThird count xs) with
    | eq1 count x r ih =>
      match r with
        | [y, z, ..t] =>
          let below := ih y [z, ..t] byComputing z t byComputing
          arithmetic [below]
        | [y] => arithmetic
        | [] => arithmetic
    | eq2 count => arithmetic

-- A tree, with a call on each side of the part.
type Tree: Type = | Leaf | Node (left: Tree) (label: Nat) (right: Tree)

def spine (t: Tree): Nat := match t with
  | Leaf => 0
  | Node l n r =>
    n
      + (match l with
        | Leaf => 0
        | Node ll m lr => spine ll + spine lr)

theorem spineSame ∀ (t: Tree): spine t = spine t := match induct (spine t) with
  | eq1 => byComputing
  | eq2 l n r ih1 ih2 => byComputing
