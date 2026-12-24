-- database-approaches.md, approach 7: the only table is a log of events,
-- appended to and never changed. What the service knows is folded from it.
-- A request reads the folded state, decides, and appends.
--
--   $ stitchwort test events.sw
namespace Probe

import Std (Bool, DecEq, Eq, List, Nat, Option, Result, Text)

-- Part 1: what would be the library is two functions' worth: appending with
-- the position expected, and folding. They are written out below for this
-- service; the generic form is `fold: (state → event → state) → List event → state`.

-- Part 2: what the service's author writes

type Booking = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat
}

type Event =
  | CourierJoined (id: Nat) (name: Text)
  | Booked (booking: Booking)
  | Delivered (id: Nat)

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

def Booking.parcel (b: Booking): Parcel :=
  { id = b.id, tracking = b.tracking, owner = b.owner, grams = b.grams, courier = b.courier, delivered = False }

def Parcel.deliveredIf (p: Parcel) (id: Nat): Parcel := if p.id == id then { p | delivered = True } else p

--| What one event does to what is known.
def Depot.apply (depot: Depot): Event → Depot
  | CourierJoined id name => { depot | couriers = [{ id, name }, ..depot.couriers] }
  | Booked booking => { depot | parcels = [booking.parcel, ..depot.parcels] }
  | Delivered id => { depot | parcels = depot.parcels.map (p => p.deliveredIf id) }

--| What is known after a log, newest event first.
def Depot.after: (log: List Event) → Depot
  | [] => { parcels = [], couriers = [] }
  | [event, ..older] => (Depot.after older).apply event

type Refusal = | CodeTaken | NoSuchCourier | NoSuchParcel

type Command = | Book (booking: Booking) | Deliver (id: Nat)

--| The events a command adds, or why not. This is where the rules are.
def Depot.decide (depot: Depot): Command → Result (List Event) Refusal
  | Book booking =>
    if depot.parcels.any (p => p.tracking == booking.tracking) then Err CodeTaken
    else
      match booking.courier with
        | Some c => if depot.couriers.any (courier => courier.id == c) then Ok [Booked booking] else Err NoSuchCourier
        | None => Ok [Booked booking]
  | Deliver id => if depot.parcels.any (p => p.id == id) then Ok [Delivered id] else Err NoSuchParcel

--| The log after a command. In a database this is one insert, refused if
--| another request appended first (a unique position in the log).
def handleCommand (log: List Event) (command: Command): Result (List Event) Refusal :=
  ((Depot.after log).decide command).map (events => events ++ log)

-- Reading is ordinary code on the folded state

def Depot.find (depot: Depot) (id: Nat): Option Parcel := depot.parcels.find (p => p.id == id)

def Depot.parcelsOf (depot: Depot) (owner: Text) (atLeast: Nat): List Parcel :=
  depot.parcels.filter (p => p.owner == owner && atLeast ≤ p.grams) |> .sortOn .grams

def Depot.carried (depot: Depot): List (Text, Text) :=
  depot.parcels.flatMap (p => (depot.couriers.filter (c => p.courier == Some c.id)).map (c => (p.tracking, c.name)))

def Depot.everyParcel (depot: Depot): List (Text, Option Text) :=
  depot.parcels.map (p => (p.tracking, (depot.couriers.find (c => p.courier == Some c.id)).map .name))

def Depot.gramsByOwner (depot: Depot): List (Text, Nat) := ((depot.parcels.map .owner).sort.dedupAdjacent).map (owner =>
  (owner, (depot.parcels.filter (p => p.owner == owner)).sumBy .grams))

-- What the author wants to be sure of

--| Every delivered parcel has its event, after any log at all: a parcel is
--| delivered only because a `Delivered` event with its id is in the log. By
--| induction on the log. A booking adds an undelivered parcel; a courier
--| changes no parcel; a delivery changes the parcels of its id, and the
--| others were delivered before, so the older log has their event.
theorem deliveredHasEvent: ∀ (log: List Event) (p: Parcel) (member: p ∈ (Depot.after
        log).parcels) (delivered: p.delivered = True) => Delivered p.id ∈ log
  | [], p, member, delivered => member.impossible
  | [CourierJoined id name, ..older], p, member, delivered => Inr (deliveredHasEvent older p member delivered)
  | [Booked booking, ..older], p, Inl isNew, delivered => rewrite <- isNew at delivered then cases
  | [Booked booking, ..older], p, Inr member, delivered => Inr (deliveredHasEvent older p member delivered)
  | [Delivered id, ..older], p, member, delivered =>
    match List.memMapElim (q => q.deliveredIf id) p (Depot.after older).parcels member with
      | Witness old (oldMember, same) =>
        match isIt: old.id == id with
          | True => Inl (rewrite <- same then Eq.cong Delivered (DecEq.sound isIt).flipped)
          | False => Inr (deliveredHasEvent older p (rewrite <- same then oldMember) delivered)

-- The pretend database is the log, and the tests

def bookingOf (id: Nat) (tracking owner: Text) (grams: Nat) (courier: Option Nat): Booking :=
  { id, tracking, owner, grams, courier }

def log: List Event := [
  Booked (bookingOf 3 "SW3" "bob" 500 (Some 7)),
  Booked (bookingOf 2 "SW2" "ada" 20 None),
  Booked (bookingOf 1 "SW1" "ada" 1200 (Some 7)),
  CourierJoined 8 "Hare",
  CourierJoined 7 "Swift"
]

def depot: Depot := Depot.after log

test "1 a parcel by id" := (depot.find 3).map .tracking == Some "SW3"
test "2 an owner's parcels over a weight, in order" := (depot.parcelsOf "ada" 10).map .tracking == ["SW2", "SW1"]
test "3 parcels with their courier" := depot.carried == [("SW3", "Swift"), ("SW1", "Swift")]
test "4 every parcel, with its courier if it has one" :=
  depot.everyParcel == [("SW3", Some "Swift"), ("SW2", None), ("SW1", Some "Swift")]
test "5 grams by owner" := depot.gramsByOwner == [("ada", 1220), ("bob", 500)]
test "6 a tracking code already taken is a value" :=
  (handleCommand log (Book (bookingOf 4 "SW1" "cy" 5 None))).map .length == Err CodeTaken
test "6 a courier that isn't there" :=
  (handleCommand log (Book (bookingOf 4 "SW4" "cy" 5 (Some 9)))).map .length == Err NoSuchCourier
test "7 delivered: the mark and the event are one thing" :=
  (handleCommand log (Deliver 2)).map (after => (Depot.after after).parcels.filter .delivered |> .map .id) == Ok [2]
test "7 no such parcel, nothing appended" := (handleCommand log (Deliver 9)).map .length == Err NoSuchParcel
