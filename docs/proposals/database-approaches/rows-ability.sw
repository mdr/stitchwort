-- database-approaches.md, approach 4: a query written as ordinary code that
-- asks a `Rows` ability for rows. It runs, and is a fine specification. But
-- a handler is given each operation and the rest of the program as a
-- function it can only call, so it can't see the test that follows: the
-- filter and the join happen in the program, a statement a row.
--
--   $ stitchwort test rows-ability.sw
namespace Probe

import Std (Bool, List, Nat, Option, Text)

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Depot = { parcels: List Parcel, couriers: List Courier }

ability Rows where
  parcel: () → {Rows} Parcel
  courier: () → {Rows} Courier

--| Parcels with their courier, written as one would say it: for each parcel,
--| for each courier, keep the pair if the parcel is that courier's.
def carried (): {Rows} Option (Text, Text) :=
  let p := Rows.parcel ()
  let c := Rows.courier ()
  if p.courier == Some c.id then Some (p.tracking, c.name) else None

--| Every answer of the program on the model, and the statements a handler
--| that talks to a database would have had to send.
def Rows.onModel (depot: Depot) (prog: () → {Rows} Option a): (List a, List Text) :=
  handle prog() with
    | return found => (found.toList, [])
    | parcel (), resume =>
      let answers := depot.parcels.map (p => resume p)
      (answers.flatMap .fst, ["select * from parcels", ..answers.flatMap .snd])
    | courier (), resume =>
      let answers := depot.couriers.map (c => resume c)
      (answers.flatMap .fst, ["select * from couriers", ..answers.flatMap .snd])

def depot: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }]
}

test "3 the join is right" := (Rows.onModel depot carried).fst == [("SW1", "Swift"), ("SW3", "Swift")]

test "but it is four statements, one for the parcels and one a parcel" :=
  (Rows.onModel depot carried).snd
    == ["select * from parcels", "select * from couriers", "select * from couriers", "select * from couriers"]
