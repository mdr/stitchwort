-- The parcel service's tables, compared with the schema the migrations
-- make (`Schema.current`, in Schema.sw, written by migrate.sw): when a
-- migration changes a table and these don't follow, the three theorems at
-- the end stop the build and say how they differ.
namespace Post

import Std (Bool, List, Nat, Option, Sql, Text, byDecision)

type Parcel = {
  id: Nat,
  tracking: Text,
  sender: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type Event = { id: Nat, parcel: Nat, kind: Text }
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Depot.carriedBy: Sql.Link Depot Parcel Courier := {
  table = "parcels",
  column = Sql.field (.courier),
  rows = .parcels,
  target = "couriers",
  key = Sql.field (.id),
  targetRows = .couriers
}

def Depot.eventOf: Sql.Link Depot Event Parcel := {
  table = "events",
  column = Sql.field (.parcel),
  rows = .events,
  target = "parcels",
  key = Sql.field (.id),
  targetRows = .parcels
}

def Couriers.table: Sql.Table Depot Courier := {
  name = "couriers",
  shape = Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name),
  whole = courier => byComputing,
  key = Sql.unique (.id),
  referredBy = [Depot.carriedBy.back],
  rows = .couriers,
  put = depot rows => { depot | couriers = rows },
  stored = depot rows => byComputing
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking sender: Text) (grams: Nat) (courier: Option Nat) (delivered: Bool) =>
    { id, tracking, sender, grams, courier, delivered })
    |> .with (.id)
    |> .with (.tracking)
    |> .with (.sender)
    |> .with (.grams)
    |> .with (.courier)
    |> .with (.delivered),
  whole = parcel => byComputing,
  key = Sql.unique (.id),
  unique = [Sql.unique (.tracking)],
  references = [Depot.carriedBy.out],
  referredBy = [Depot.eventOf.back],
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Events.table: Sql.Table Depot Event := {
  name = "events",
  shape = Sql.Shape.of ((id parcel: Nat) (kind: Text) => { id, parcel, kind })
    |> .with (.id)
    |> .with (.parcel)
    |> .with (.kind),
  whole = event => byComputing,
  key = Sql.unique (.id),
  references = [Depot.eventOf.out],
  rows = .events,
  put = depot rows => { depot | events = rows },
  stored = depot rows => byComputing
}

theorem couriersFit: Couriers.table.faults Schema.current = [] := byDecision
theorem parcelsFit: Parcels.table.faults Schema.current = [] := byDecision
theorem eventsFit: Events.table.faults Schema.current = [] := byDecision

def parcelsOf (sender: Text): Sql.Query Depot Parcel := Parcels.table.all |> .whereIs (.sender) sender
