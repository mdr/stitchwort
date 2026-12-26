-- A `match` on a `match` whose arms have numbers with no written type: the
-- inner one is finished first, and its type, `List Nat`, is compared with
-- the outer one's expression once the number has its default (SW-8706).
import Std (List, Nat, Option)

def ignored: Nat :=
  match (match Some (1: Nat) with
    | Some m => [2]
    | None => []) with
    | x => 0

def number: Nat :=
  match (match Some (1: Nat) with
    | Some m => 2
    | None => 3) with
    | x => x

def split (option: Option Nat): Nat :=
  match (match option with
    | Some m => [2]
    | None => [3, 4]) with
    | [] => 0
    | [x, ..rest] => x + rest.length

theorem splitExample: split None = 4 := byComputing
