-- A local definition in a `decreasing` body that recurses and calls the
-- definition it's in, through a `match` that is lifted to a helper of its
-- own. The local definition and that helper call each other, so the lemmas
-- `decreasing` generates for them (that each gives the same result for two
-- recursive calls that agree) refer to each other too, and are defined
-- together, their recursion checked as the helpers' is. Every call of the
-- definition still has its decrease proved.

import Std (List, Nat, Set)

def walk (n: Nat) (xs: List Nat): Nat
    decreasing n
:=
  if smaller: n - 1 < n then
    def loop (ys: List Nat) (acc: Nat): Nat := match ys with
      | [] => acc
      | [_, ..rest] =>
        match walk (n - 1) rest with
          | 0 => loop rest acc
          | more => loop rest (acc + more)
    loop xs 1
  else 0

-- The shape of a search: a loop over one variable's values, each value
-- searched with that variable settled, the decrease given in the call.
def countPaths (pending: Set Nat) (values: List Nat): Nat
    decreasing pending.size
:=
  match pending.popMin with
    | None => 1
    | Some (chosen, _) =>
      if present: chosen ∈ pending then
        def tryEach (left: List Nat) (found: Nat): Nat := match left with
          | [] => found
          | [value, ..rest] =>
            if value == 0 then tryEach rest found
            else
              match countPaths
                (pending.remove chosen)
                values
                [decreasing := Set.removeSmaller pending chosen present] with
                | more => tryEach rest (found + more)
        tryEach values 0
      else 0

test "walk" := walk 3 [1, 2] == 4
test "countPaths" := countPaths [1, 2, 3].toSet [0, 5, 7] == 8
