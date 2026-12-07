-- A `match` on a recursive call in an arm of another `match` on one. The
-- outer `match` gets an equation (`%found`), since its arms call the
-- definition; its helper must not take it, as nothing uses it and its
-- type mentions the recursive call, which the lemmas `decreasing`
-- generates can't rewrite.

import Std (Fail, Nat, Option, Result, Set, Text)

def walk (unvisited: Set Nat) (n: Nat): Result Nat Text
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match walk (unvisited.remove n) (n + 1) with
      | Err problem => Err problem
      | Ok a =>
        match walk (unvisited.remove n) (n + 2) with
          | Err problem => Err problem
          | Ok b => Ok (a + b)
  else Err "loop"

-- Three deep.
def walkDeep (unvisited: Set Nat) (n: Nat): Result Nat Text
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match walkDeep (unvisited.remove n) (n + 1) with
      | Err problem => Err problem
      | Ok a =>
        match walkDeep (unvisited.remove n) (n + 2) with
          | Err problem => Err problem
          | Ok b =>
            match walkDeep (unvisited.remove n) (n + 3) with
              | Err problem => Err problem
              | Ok c => Ok (a + b + c)
  else Ok 1

-- With an ability.
def walkFail (unvisited: Set Nat) (n: Nat): {Fail} Option Nat
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match walkFail (unvisited.remove n) (n + 1) with
      | None => None
      | Some a =>
        match walkFail (unvisited.remove n) (n + 2) with
          | None => None
          | Some b => Some (a + b)
  else if n > 10 then Fail.fail "ran off the end"
  else Some 1

-- The outer equation named, and unused.
def walkNamed (unvisited: Set Nat) (n: Nat): Result Nat Text
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match outer: walkNamed (unvisited.remove n) (n + 1) with
      | Err problem => Err problem
      | Ok a =>
        match walkNamed (unvisited.remove n) (n + 2) with
          | Err problem => Err problem
          | Ok b => Ok (a + b)
  else Ok 1

-- Both equations named, and unused.
def walkBothNamed (unvisited: Set Nat) (n: Nat): Result Nat Text
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match outer: walkBothNamed (unvisited.remove n) (n + 1) with
      | Err problem => Err problem
      | Ok a =>
        match inner: walkBothNamed (unvisited.remove n) (n + 2) with
          | Err problem => Err problem
          | Ok b => Ok (a + b)
  else Ok 1

test "walk" := walk [1, 2, 3].toSet 1 == Err "loop"
test "walkDeep" := walkDeep [1, 2].toSet 1 == Ok 5
test "walkNamed" := walkNamed [1, 2].toSet 1 == Ok 3
test "walkBothNamed" := walkBothNamed [1, 2].toSet 1 == Ok 3
test "walkFail" := Fail.toOption (() => walkFail [1, 2].toSet 1) == Some (Some 3)
