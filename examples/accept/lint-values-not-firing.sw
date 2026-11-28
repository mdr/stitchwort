-- The lints `to-set`, `option-map`, `bool-compare` and `is-empty` read
-- names as the checker resolves them, and the types it found. None fires
-- here: a set literal, this file's own `fromList` and `length`, an `Option`
-- `match` with other work in it, an `if` on a proposition, and the length
-- of a list compared with another number.
import Std (List, Nat, Option, Bool, Set)

type Bag = | Make (items: List Nat)

def Bag.fromList (items: List Nat): Bag := Make items

def Bag.length (bag: Bag): Nat := bag.items.length

def literal: Set Nat := Set.fromList [3, 1, 2]

def own (items: List Nat): Bag := Bag.fromList items

def emptyBag (bag: Bag): Bool := bag.length == 0

def tracked (found: Option Nat): Option Nat := match found with
  | None => Some 0
  | Some n => Some (n + 1)

def small (n: Nat): Bool := if n < 3 then True else False

def exactlyThree (xs: List Nat): Bool := xs.length == 3

def same (n: Nat): Bool := n == n
