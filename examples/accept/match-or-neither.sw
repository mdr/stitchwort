-- A `match` with no name on `p || q` tells its `False` arm that neither holds,
-- as the `else` of `if p || q` knows (SW-7872): through another fact (`same`),
-- a `let`, or what an arm around it knows.
import Std (List, Nat)

def sized (xs: List Nat) (n i skip: Nat) (same: n = xs.length): Nat := match i >= n || skip == 3 with
  | True => 0
  | False => xs.getLt i

def named (xs: List Nat) (i skip: Nat): Nat :=
  let n := xs.length
  match i >= n || skip == 3 with
    | True => 0
    | False => xs.getLt i

def nested (xs: List Nat) (i j skip: Nat): Nat := match i >= xs.length || skip == 3 with
  | True => 0
  | False =>
    match j >= xs.length || xs.getLt i == skip with
      | True => 1
      | False => xs.getLt j

test "neither" := sized [5, 6] 2 1 0 byComputing == 6 ∧ named [5, 6] 1 3 == 0 ∧ nested [5, 6] 0 1 4 == 6
