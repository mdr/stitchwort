namespace Tracking.Store

import Std (Clock, Fail, Instant, List, Nat, Option, Sql, Text, Throw)
import Tracking.Carrier (Standing)

--| A parcel as the carrier last described it. `id` is the carrier's, and stays when the tracking number changes.
@[sql]
type Parcel = {
  id: Nat,
  number: Text,
  shipment: Text,
  reference: Option Text,
  status: Standing,
  message: Text,
  updated: Instant
}

--| What somebody of the shop wrote about a parcel. The carrier has no part in it.
@[sql]
type Note = { id: Nat, parcel: Nat, body: Text, written: Instant }

--| When the last sync that read every page began. One row, number 1.
@[sql]
type Sync = { id: Nat, started: Instant }

type Shop = { parcels: List Parcel, notes: List Note, syncs: List Sync }

def Shop.noteOf: Sql.Link Shop Note Parcel := Sql.link .notes .parcel (to := .parcels) (key := .id)

def Parcels.table: Sql.Table Shop Parcel := Sql.table .parcels (key := .id) |> .referredToBy Shop.noteOf

def Notes.table: Sql.Table Shop Note := Sql.table .notes (key := .id) |> .withMade .id |> .refersBy Shop.noteOf

def Syncs.table: Sql.Table Shop Sync := Sql.table .syncs (key := .id)

def Tables.all: List Sql.Described := [Parcels.table.described, Notes.table.described, Syncs.table.described]

def parcelById (id: Nat): Sql.Query Shop Parcel := Parcels.table.all |> .whereIs .id id

--| Carriers use a number again after some years: the parcel that changed last is meant.
def parcelByNumber (number: Text): Sql.Ordered Shop Parcel Parcel :=
  Parcels.table.all |> .whereIs .number number |> .ordered (Sql.descending .updated) |> .thenBy (Sql.descending .id)

def notesOn (parcel: Nat): Sql.Ordered Shop Note Note := Notes.table.all |> .whereIs .parcel parcel |> .orderBy .id

def lastSync: Sql.Query Shop Sync := Syncs.table.all |> .whereIs .id 1

--| What became of one parcel of a page.
type Kept = | Saved | Known | Passed (why: Text)

--| Saves a parcel, unless the row we have is as new. So two syncs at once can't put an old state over a newer one.
@[allow "unused-ability"] -- the laws for a program that calls take a part that doesn't in this row, clock included
def keepNewer (parcel: Parcel): {Clock, Sql Shop, Fail, Throw r} Kept := Sql.transaction (() =>
  match (parcelById parcel.id).first.fetch with
    | Some row if row.updated ≥ parcel.updated => Known
    | _ =>
      match (Parcels.table.insertOrChange parcel).save with
        | Ok _ => Saved
        | Err clash => Passed "parcel ${parcel.id}: ${clash}")

def keep (parcel: Parcel): {Clock, Sql Shop, Fail, Throw r} Kept :=
  match (Parcels.table.insertOrChange parcel).refused with
    | Some clash => Passed "parcel ${parcel.id}: ${clash}"
    | None => keepNewer parcel
