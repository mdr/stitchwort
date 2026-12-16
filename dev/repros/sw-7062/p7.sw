namespace P7
import Std (Array, List, Nat, Option)

def stepOne (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (if a.size > 1000 then a else a.push i)
  | None => None

def stepIf (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a =>
    match state with
      | Some b => Some (if b.size > 1000 then b else a.push i)
      | None => None
  | None => None

def stepIfBool (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a =>
    match state with
      | Some b => Some (if b.size == 7 then b else a.push i)
      | None => None
  | None => None

def main(): {IO} () :=
  let s := Some (Array.replicate (count := 100) 0)
  IO.print (stepOne s 1 |> .isSome).toText
