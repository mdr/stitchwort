-- expect-warning: L-MATCH-LAMBDA
-- A lambda that only matches on its parameter is `match | p => e`, with no
-- parameter and no `match … with`: the lint `match-lambda` says so, and its
-- fix writes it (the same term). A guard stays with its alternative.
import Std (List, Nat, Bool)

type Op = | Add | Multiply

def fits (last target: Nat) (operators: List Op): Bool := operators.any (op =>
  match op with
    | Add => last + 1 <= target
    | Multiply => last * 2 <= target)

def costs (operators: List Op): List Nat := operators.map (op =>
  match op with
    | Add => 1
    | Multiply => 2)

def sizes (xs: List Nat): List Nat := xs.map (x =>
  match x with
    | n if n < 10 => 1
    | _ => 2)
