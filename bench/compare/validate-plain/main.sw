-- N order records (default 20000000) from a Park-Miller generator (seed 42),
-- every tenth one made invalid in turn by its age, quantity or price. Each is
-- checked by code that fails three calls down; the failure is caught for each
-- record, and the failures are counted by message.
--
-- The plain twin of `validate`: the same checks with each failure a `Result`
-- passed up by hand. Its Lean partner is `validate`'s (an exception monad),
-- which makes it a mixed pair.
import Std (Fail, IO, List, Map, Nat, Result)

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

def checkAge (age: Nat): Result () Text := if age >= 18 then Ok () else Err "under age"

def checkCustomer (order: Order): Result () Text := checkAge order.age

def checkQuantity (quantity: Nat): Result Nat Text := if quantity > 0 then Ok quantity else Err "empty order"

def checkPrice (price: Nat): Result Nat Text := if price > 0 then Ok price else Err "free item"

def lineValue (order: Order): Result Nat Text := match checkQuantity order.quantity with
  | Err message => Err message
  | Ok quantity =>
    match checkPrice order.price with
      | Err message => Err message
      | Ok price => Ok (quantity * price)

--| The value of a valid order.
def checkOrder (order: Order): Result Nat Text := match checkCustomer order with
  | Err message => Err message
  | Ok _ => lineValue order

type Tally = { valid: Nat, total: Nat, faults: Map Text Nat }

def count (tally: Tally) (order: Order): Tally := match checkOrder order with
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
