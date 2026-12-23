-- Every way of placing N queens on an N by N board so that no two attack each
-- other, one row at a time by backtracking: the solutions are collected in a
-- list and counted. The argument is N (default 12, which gives 14200).
--
-- Lean has no handler that resumes several times, so this is what stands in
-- for Stitchwort's `Each`: `flatMap` over the columns (lean-lang.org/doc/
-- reference/latest/, "Linked Lists"), with recursion by pattern ("Recursive
-- Definitions"). `placed` holds the columns of the rows so far, newest first.

def safe (column : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | distance, queen :: rest =>
    column != queen && column + distance != queen && queen + distance != column
      && safe column (distance + 1) rest

def place (columns : List Nat) : Nat → List Nat → List (List Nat)
  | 0, placed => [placed]
  | rows + 1, placed =>
    columns.flatMap fun column =>
      if safe column 1 placed then place columns rows (column :: placed) else []

def main (args : List String) : IO Unit := do
  let size := match args with
    | [text] => text.toNat!
    | _ => 12
  IO.println s!"{(place (List.range size) size []).length}"
