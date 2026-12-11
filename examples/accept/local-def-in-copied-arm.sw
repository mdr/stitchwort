-- A local definition in an arm checked in several cases (a `_` arm, which
-- covers `None`, `Some Rock` and `Some Dust` here) is elaborated once per
-- case, each copy its own definition: the first named `pick.f`, the others
-- numbered apart (SW-6567, from AoC 2026 day 9).

import Std (Nat, Option)

type Tile = | Rock | Dust | Mark (n: Nat)

def pick (t: Option Tile) (k: Nat): Nat := match t with
  | Some (Mark n) => n
  | _ =>
    def f (x: Nat): Nat := x + k
    f 1

test "pick (Some (Mark 7)) 3" := pick (Some (Mark 7)) 3 == 7
test "pick (Some Rock) 3" := pick (Some Rock) 3 == 4
test "pick None 5" := pick None 5 == 6

-- An arm of an arm, with a local definition inside a local definition.
def nested (t u: Option Tile) (k: Nat): Nat := match t with
  | Some (Mark n) => n
  | _ =>
    match u with
      | Some (Mark m) => m
      | _ =>
        def g (x: Nat): Nat :=
          def h (y: Nat): Nat := y + k
          h x + 1
        g 10

test "nested None (Some (Mark 2)) 0" := nested None (Some (Mark 2)) 0 == 2
test "nested (Some Dust) None 4" := nested (Some Dust) None 4 == 15
test "nested (Some (Mark 9)) None 4" := nested (Some (Mark 9)) None 4 == 9
