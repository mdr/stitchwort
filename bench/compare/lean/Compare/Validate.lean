import Std.Data.TreeMap

-- N order records (default 20000000) from a Park-Miller generator (seed 42),
-- every tenth one made invalid in turn by its age, quantity or price. Each is
-- checked by code that fails three calls down; the failure is caught for each
-- record, and the failures are counted by message.
--
-- Idioms: failure in the `Except String` monad with `do` and `throw`
-- (lean-lang.org/doc/reference/latest/, "Functors, Monads and do-Notation"),
-- a `match` on the result for each record, and `Std.TreeMap` for the counts
-- ("Maps and Sets").

structure Order where
  age : Nat
  quantity : Nat
  price : Nat

def nextDraw (seed : Nat) : Nat := seed * 48271 % 2147483647

-- Order number `index`: every tenth is invalid, the three faults in turn.
def orderFor (index draw : Nat) : Order :=
  let good : Order :=
    { age := 18 + draw % 60, quantity := 1 + draw / 100 % 9, price := 1 + draw / 10000 % 1000 }
  if index % 10 != 9 then good
  else match index / 10 % 3 with
    | 0 => { good with age := 5 }
    | 1 => { good with quantity := 0 }
    | _ => { good with price := 0 }

def checkAge (age : Nat) : Except String Unit := do
  unless age ≥ 18 do throw "under age"

def checkCustomer (order : Order) : Except String Unit := checkAge order.age

def checkQuantity (quantity : Nat) : Except String Nat := do
  unless quantity > 0 do throw "empty order"
  return quantity

def checkPrice (price : Nat) : Except String Nat := do
  unless price > 0 do throw "free item"
  return price

def lineValue (order : Order) : Except String Nat := do
  return (← checkQuantity order.quantity) * (← checkPrice order.price)

-- The value of a valid order.
def checkOrder (order : Order) : Except String Nat := do
  checkCustomer order
  lineValue order

def main (args : List String) : IO Unit := do
  let size := match args with
    | [text] => text.toNat!
    | _ => 20000000
  let mut valid := 0
  let mut total := 0
  let mut faults : Std.TreeMap String Nat := {}
  let mut seed := 42
  for index in [0:size] do
    seed := nextDraw seed
    match checkOrder (orderFor index seed) with
    | .ok value =>
      valid := valid + 1
      total := total + value
    | .error message => faults := faults.insert message (faults.getD message 0 + 1)
  IO.println s!"valid {valid}, total {total}"
  for (message, times) in faults do
    IO.println s!"{message}: {times}"
