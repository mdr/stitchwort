-- What `List.toMap` costs on 250,000 pairs already in key order, the conversion that ends
-- `Graph.distances` with a numbering. Run with an argument `list` to build the list only.
import Std (Fail, IO, List, Map, Nat, Option, Text)

type Position = { row: Nat, column: Nat }

def entries (side: Nat): List (Position, Nat) :=
  [for row in 0 ..< side, column in 0 ..< side => (({ row, column }: Position), row + column)]

def main(): {IO, Fail} () :=
  let all := entries 500
  match IO.args() with
    | ["list"] => IO.print "${all.length}"
    | _ => IO.print "${all.toMap.getOr { row = 499, column = 499 } 0}"
