namespace Tracking.Api

-- The calls between the shop's parcel service and its other programs, once for both sides.
import Std (Http, Instant, List, Nat, Option, Result, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Get, Post)
import Tracking.Carrier (Standing)

@[json]
type Synced = { @[json.digits] saved: Nat, passedOver: List Text }

@[json]
type Remark = { body: Text, written: Instant }

--| A parcel in a list.
@[json]
type Line = { number: Text, status: Standing, message: Text, updated: Instant }

@[json]
type Listing = { parcels: List Line, next: Option Text }

@[json]
type Shown = { parcel: Line, reference: Option Text, notes: List Remark }

@[json]
type NoParcel = { noParcel: Text }

@[json]
type NewNote = { body: Text }

--| `after` is the `next` of the page before.
type Wanted = { status: Option Standing, after: Option Text }

def Desk.sync: Endpoint () Synced := Endpoint.fixed Post (Path.from "sync") Synced

def Paths.parcels: Path Wanted :=
  Path.of (status after => { status, after })
    |> .at "parcels"
    |> .query .status (Hole.openSpelled "status" Standing.spelling)
    |> .query .after (Hole.text "after")
    |> .path

def Paths.parcel: Path Text := Path.from "parcels" |> .hole (Hole.text "number")

def Desk.parcels: Endpoint Wanted Listing := Endpoint.on Get Paths.parcels Listing

def Desk.parcel: Endpoint Text (Result Shown NoParcel) :=
  Endpoint.on Get Paths.parcel Shown |> .refusing Status.notFound NoParcel

def Desk.note: Endpoint (Text, NewNote) (Result Remark NoParcel) :=
  Endpoint.on Post (Paths.parcel |> .at "note" |> .body NewNote) Remark (status := Status.created)
    |> .refusing Status.notFound NoParcel
