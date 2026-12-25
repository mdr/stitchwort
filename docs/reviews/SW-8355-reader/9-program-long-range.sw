-- Finding 2 in a program, not a proof: a named `match` on something made of the
-- condition's element, under a long range (`digits`): 1 ms before, 0.3 s now. The
-- other two, whose `match` doesn't mention `cents`, are as quick as before.
import Std (List, Nat, Option)

def price (table: List Nat) (cents: Nat): Nat :=
  if cents ∈ 0 ..< 1000000 then
    match found: table.head with
      | Some first => first + cents
      | None => 0
  else 0

def priceLong (table: List Nat) (cents: Nat): Nat :=
  if cents ∈ 0 ..< 100000000 then
    match found: table.head with
      | Some first => first + cents
      | None => 0
  else 0

def digits (cents: Nat): Nat :=
  if cents ∈ 1 ..< 100000000 then
    match whole: cents / 100 with
      | 0 => cents
      | Succ more => more
  else 0
