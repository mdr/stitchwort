-- The parcel service's tables, compared with the schema the migrations
-- make (`Schema.current`, in Schema.sw, written by migrate.sw): when a
-- migration changes a table and these don't follow, the three theorems at
-- the end stop the build and say how they differ.
namespace Post

import Std (Bool, List, Nat, Option, Sql, Text, byDecision)

@[sql]
type Parcel = {
  id: Nat,
  tracking: Text,
  sender: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}

@[sql]
type Courier = { id: Nat, name: Text }

@[sql]
type Event = { id: Nat, parcel: Nat, kind: Text }

type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event
}

def Depot.carriedBy: Sql.Link Depot Parcel Courier := Sql.link .parcels .courier (to := .couriers) (key := .id)

def Depot.eventOf: Sql.Link Depot Event Parcel := Sql.link .events .parcel (to := .parcels) (key := .id)

def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id) |> .referredToBy Depot.carriedBy

def Parcels.table: Sql.Table Depot Parcel :=
  Sql.table .parcels (key := .id) |> .withUnique .tracking |> .refersBy Depot.carriedBy |> .referredToBy Depot.eventOf

def Events.table: Sql.Table Depot Event := Sql.table .events (key := .id) |> .refersBy Depot.eventOf

theorem couriersFit: Couriers.table.faults Schema.current = [] := byDecision
theorem parcelsFit: Parcels.table.faults Schema.current = [] := byDecision
theorem eventsFit: Events.table.faults Schema.current = [] := byDecision

def parcelsOf (sender: Text): Sql.Query Depot Parcel := Parcels.table.all |> .whereIs (.sender) sender
