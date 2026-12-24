-- database-approaches.md, approach 6: the service is written against a small
-- repository (an ability, in the service's own words), and specified by pure
-- functions on a model of the tables. Proofs are about those functions. The
-- storage layer, which would send SQL, is a second handler of the same
-- ability; that it agrees with the model is a separate claim.
--
--   $ stitchwort test repository.sw
namespace Probe

import Std (Bool, DecEq, Exists, List, Nat, Option, Result, Text)

-- There is no library part: everything below is the service's author's.

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

type Refusal = | CodeTaken | NoSuchCourier | NoSuchParcel

-- The specification: what each request means, as a pure function of the tables

def Depot.find (depot: Depot) (id: Nat): Option Parcel := depot.parcels.find (p => p.id == id)

def Depot.parcelsOf (depot: Depot) (owner: Text) (atLeast: Nat): List Parcel :=
  depot.parcels.filter (p => p.owner == owner && atLeast ≤ p.grams) |> .sortOn .grams

def Depot.carried (depot: Depot): List (Text, Text) :=
  depot.parcels.flatMap (p => (depot.couriers.filter (c => p.courier == Some c.id)).map (c => (p.tracking, c.name)))

--| Every parcel with its courier's name, if it has one. This looks the
--| courier up, which is a left join only because no two couriers share an id.
def Depot.everyParcel (depot: Depot): List (Text, Option Text) :=
  depot.parcels.map (p => (p.tracking, (depot.couriers.find (c => p.courier == Some c.id)).map .name))

def Depot.gramsByOwner (depot: Depot): List (Text, Nat) := ((depot.parcels.map .owner).sort.dedupAdjacent).map (owner =>
  (owner, (depot.parcels.filter (p => p.owner == owner)).sumBy .grams))

def Depot.hasCourier (depot: Depot): Option Nat → Bool
  | None => True
  | Some id => depot.couriers.any (c => c.id == id)

def Depot.book (depot: Depot) (parcel: Parcel): Result Depot Refusal :=
  if depot.parcels.any (p => p.tracking == parcel.tracking) then Err CodeTaken
  else if depot.hasCourier parcel.courier then Ok { depot | parcels = depot.parcels ++ [parcel] }
  else Err NoSuchCourier

def Parcel.deliveredIf (p: Parcel) (id: Nat): Parcel := if p.id == id then { p | delivered = True } else p

--| Mark the parcel delivered and record the event: both, or a refusal.
def Depot.deliver (depot: Depot) (id: Nat): Result Depot Refusal :=
  if depot.parcels.any (p => p.id == id) then
    Ok { depot |
      parcels = depot.parcels.map (p => p.deliveredIf id),
      events = [{ parcel = id, kind = "delivered" }, ..depot.events]
    }
  else Err NoSuchParcel

-- The repository: what the service may ask of its storage

ability Store where
  find: Nat → {Store} Option Parcel
  parcelsOf: (Text, Nat) → {Store} List Parcel
  book: Parcel → {Store} Result () Refusal
  deliver: Nat → {Store} Result () Refusal

--| The repository answered from the model. A refused write leaves the model as it was.
def Store.onModel (start: Depot) (prog: () → {Store | e} a): {e} (a, Depot) :=
  let run: Depot → {e} (a, Depot) :=
    handle prog() with
      | return result => depot => (result, depot)
      | find id, resume => depot => resume (depot.find id) depot
      | parcelsOf (owner, atLeast), resume => depot => resume (depot.parcelsOf owner atLeast) depot
      | book parcel, resume => depot =>
        match depot.book parcel with
          | Ok after => resume (Ok ()) after
          | Err refusal => resume (Err refusal) depot
      | deliver id, resume => depot =>
        match depot.deliver id with
          | Ok after => resume (Ok ()) after
          | Err refusal => resume (Err refusal) depot
  run start

-- The service: a request's logic, knowing nothing of tables

--| Book a parcel and say what its owner now has waiting, heaviest last.
def bookAndList (parcel: Parcel): {Store} Result (List Text) Refusal := match Store.book parcel with
  | Err refusal => Err refusal
  | Ok _ => Ok ((Store.parcelsOf (parcel.owner, 0)).map .tracking)

-- What the author wants to be sure of

--| Every delivered parcel has its event. No constraint in a database can say
--| this: it is kept only if every write keeps it.
def Depot.Recorded (depot: Depot): Prop :=
  ∀ (p ∈ depot.parcels) => p.delivered = True → ∃ (e ∈ depot.events) => e.parcel = p.id

--| Delivering keeps it: after any delivery, every delivered parcel still has
--| its event, the new one included. A parcel of the list afterwards is an
--| old one, changed or not; if it is the one delivered, the new event is
--| its; if not, it was delivered before and its old event is still there.
theorem Depot.deliverRecorded ∀ (depot after: Depot) (id: Nat) (before: depot.Recorded)
    (done: depot.deliver id = Ok after):
    after.Recorded :=
  match known: depot.parcels.any (p => p.id == id) with
    | True =>
      (rewrite <- Result.okInjective done then
        (p member wasDelivered =>
          match List.memMapElim (q => q.deliveredIf id) p depot.parcels member with
            | Witness old (oldMember, same) =>
              match isIt: old.id == id with
                | True => (
                  { parcel = id, kind = "delivered" },
                  Inl byComputing,
                  (rewrite <- same then (DecEq.sound isIt).flipped)
                )
                | False =>
                  let unchanged: old = p := same
                  match before old oldMember (rewrite unchanged then wasDelivered) with
                    | (e, eMember, eIsIts) => (e, Inr eMember, rewrite <- unchanged then eIsIts)))

--| "Code taken" is said only when it is: a booking refused that way clashes
--| with a parcel that is there.
theorem Depot.codeTakenIsAClash ∀ (depot: Depot) (parcel: Parcel)
    (refused: depot.book parcel = Err CodeTaken):
    ∃ (p ∈ depot.parcels) => p.tracking = parcel.tracking :=
  match known: depot.parcels.any (p => p.tracking == parcel.tracking) with
    | True =>
      List.anyTrueElim depot.parcels
        (p => p.tracking == parcel.tracking)
        (∃ (p ∈ depot.parcels) => p.tracking = parcel.tracking)
        known
        (p member same => (p, member, DecEq.sound same))
    | False => cases

--| And a clash and a missing courier are the only ways a booking fails: with
--| a new code and a courier that is there, the parcel is added and nothing
--| else changes.
theorem Depot.bookSucceeds ∀ (depot: Depot) (parcel: Parcel)
    (fresh: depot.parcels.any (p => p.tracking == parcel.tracking) = False)
    (carried: depot.hasCourier parcel.courier = True):
    depot.book parcel = Ok { depot | parcels = depot.parcels ++ [parcel] } :=
  rewrite fresh, carried

-- A transaction whose row of abilities is closed: only `Store` may happen
-- inside, so nothing else (a print, a call to another service) can.

--| Run the writes of `body` together: saved if it gives `Ok`, and the tables
--| as they were if it gives `Err`.
def Store.together (start: Depot) (body: () → {Store} Result a Refusal): (Result a Refusal, Depot) :=
  match Store.onModel start body with
    | (Ok value, after) => (Ok value, after)
    | (Err refusal, _) => (Err refusal, start)

def bookThenDeliver (parcel: Parcel) (other: Nat): {Store} Result () Refusal := match Store.book parcel with
  | Err refusal => Err refusal
  | Ok _ => Store.deliver other

-- The pretend database and the tests

def depot: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }],
  events = []
}

def parcel4 (tracking: Text) (courier: Option Nat): Parcel :=
  { id = 4, tracking, owner = "ada", grams = 5, courier, delivered = False }

test "1 a parcel by id" := (depot.find 3).map .tracking == Some "SW3"
test "2 an owner's parcels over a weight, in order" := (depot.parcelsOf "ada" 10).map .tracking == ["SW2", "SW1"]
test "3 parcels with their courier" := depot.carried == [("SW1", "Swift"), ("SW3", "Swift")]
test "4 every parcel, with its courier if it has one" :=
  depot.everyParcel == [("SW1", Some "Swift"), ("SW2", None), ("SW3", Some "Swift")]
test "5 grams by owner" := depot.gramsByOwner == [("ada", 1220), ("bob", 500)]
test "6 a tracking code already taken is a value" :=
  (depot.book (parcel4 "SW1" None)).map (d => d.parcels.length) == Err CodeTaken
test "6 a courier that isn't there" :=
  (depot.book (parcel4 "SW4" (Some 9))).map (d => d.parcels.length) == Err NoSuchCourier
test "7 delivered, with its event" :=
  (depot.deliver 2).map (d => (d.parcels.filter .delivered |> .map .id, d.events.length)) == Ok ([2], 1)
test "7 both or neither" := (depot.deliver 9).map (d => d.events.length) == Err NoSuchParcel

test "the service, through the repository" :=
  (Store.onModel depot (() => bookAndList (parcel4 "SW4" None))).fst == Ok ["SW4", "SW2", "SW1"]

test "a refused booking leaves the tables as they were" :=
  (Store.onModel depot (() => bookAndList (parcel4 "SW1" None))).snd.parcels.length == 3

test "7 together: the booking is not saved when the delivery is refused" :=
  (Store.together depot (() => bookThenDeliver (parcel4 "SW4" None) 9)).snd.parcels.length == 3

test "7 together: both saved" :=
  (Store.together depot (() => bookThenDeliver (parcel4 "SW4" None) 2)).snd.parcels.length == 4
