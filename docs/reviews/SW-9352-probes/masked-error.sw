-- The mistake is in the last arm but one: `same` is `x = y`, and `y = x` is
-- wanted. What is reported is the `rewrite` above it, which is right: with a
-- `?` for that arm, or with `Eq.flipped same` in it (masked-right.sw), it checks.
import Std (Eq, List, Nat)

def numbered (xs: List Nat): (List Nat, List Nat) := (xs, xs.map (x => x + 1))

def grown (xs: List Nat): List Nat :=
  let (_, more) := numbered xs
  more.flatMap (x => [x])

theorem fromGrown ∀ (xs: List Nat) (y: Nat) (ys: List Nat)
    (is: grown xs = ys)
    (isIn: y ∈ ys):
    ∃ (x ∈ (numbered xs).snd) => y = x :=
  match both: numbered xs with
    | (first, more) =>
      rewrite both at is then
        rewrite <- is at isIn then
          let (x, among, inside) := List.memFlatMap.forward isIn
          match inside with
            | Inl same => (x, (rewrite both then among), same)
            | Inr no => cases
