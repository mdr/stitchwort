-- N order records (default 20000000) from a Park-Miller generator (seed 42),
-- every tenth one made invalid in turn by its age, quantity or price. Each is
-- checked by code that fails three calls down; the failure is caught for each
-- record, and the failures are counted by message.
import Std (Fail, IO, List, Map, Nat)

type Order = { age: Nat, quantity: Nat, price: Nat }

def nextDraw (seed: Nat): Nat := seed * 48271 % 2147483647

--| Order number `index`: every tenth is invalid, the three faults in turn.
def orderFor (index draw: Nat): Order :=
  let good: Order := { age = 18 + draw % 60, quantity = 1 + draw / 100 % 9, price = 1 + draw / 10000 % 1000 }
  if index % 10 != 9 then good
  else
    match index / 10 % 3 with
      | 0 => { good | age = 5 }
      | 1 => { good | quantity = 0 }
      | _ => { good | price = 0 }

def checkAge (age: Nat): {Fail} () := Fail.ensure (age >= 18) "under age"

def checkCustomer (order: Order): {Fail} () := checkAge order.age

def checkQuantity (quantity: Nat): {Fail} Nat :=
  Fail.ensure (quantity > 0) "empty order"
  quantity

def checkPrice (price: Nat): {Fail} Nat :=
  Fail.ensure (price > 0) "free item"
  price

def lineValue (order: Order): {Fail} Nat := checkQuantity order.quantity * checkPrice order.price

--| The value of a valid order.
def checkOrder (order: Order): {Fail} Nat :=
  checkCustomer order
  lineValue order

type Tally = { valid: Nat, total: Nat, faults: Map Text Nat }

def count (tally: Tally) (order: Order): Tally := match Fail.toResult (() => checkOrder order) with
  | Ok value => { tally | valid = tally.valid + 1, total = tally.total + value }
  | Err message => { tally | faults = tally.faults.insertWith message 1 Nat.add }

--| Checks `left` more orders, from number `index`, each made as it is reached.
def checkAll (seed index: Nat) (tally: Tally): Nat → Tally
  | Zero => tally
  | Succ left =>
    let draw := nextDraw seed
    checkAll draw (index + 1) (count tally (orderFor index draw)) left

def main(): {IO, Fail} () :=
  let size := match IO.args() with
    | [] => 20000000
    | [text] => Fail.need text.toNat "expected no arguments, or a count"
    | _ => Fail.fail "expected no arguments, or a count"
  let tally := checkAll 42 0 { valid = 0, total = 0, faults = Map.empty } size
  IO.print "valid ${tally.valid}, total ${tally.total}"
  tally.faults.foldLeft () (_ message times => IO.print "${message}: ${times}")
