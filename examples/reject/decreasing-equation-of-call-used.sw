-- expect-error: E-DECREASING
-- A `match` on a recursive call, whose named equation (`outer`) a proof in
-- its arm uses: `decreasing` can't take it yet, so the message names it
-- and suggests moving the `match` into a function of the call's result.
import Std (Nat, Result, Set, Text)

def keep [r: Result Nat Text] (a: Nat) (same: r = Ok a): Nat := a

def walk (unvisited: Set Nat) (n: Nat): Result Nat Text
    decreasing unvisited.size
:=
  if present: n ∈ unvisited then
    let fewer := Set.removeSmaller unvisited n present
    match outer: walk (unvisited.remove n) (n + 1) with
      | Err problem => Err problem
      | Ok a =>
        let kept := keep a outer
        match walk (unvisited.remove n) (n + 2) with
          | Err problem => Err problem
          | Ok b => Ok (kept + b)
  else Ok 1
