namespace Tracking.Sync

import Std (Clock, Duration, Fail, Instant, Json, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (Client, Origin)
import Std.Json.Tried (Bad, Good)
import Tracking.Carrier (CarrierParcel, Sendcloud, Shipment, ShipmentPage)
import Tracking.Store (Kept, Parcel, Shop, Syncs, keep, lastSync)

--| What a sync did, up to where it got. `broke` is why it didn't read every page.
type Report = { kept: List Kept, broke: Option Text }

def Kept.isSaved: Kept → Bool := matches | Saved

def Report.saved (report: Report): Nat := (report.kept.filter .isSaved).length

--| A line for each parcel that was passed over.
def Report.passed (report: Report): List Text := report.kept.filterMap (match some | Passed why => why)

def CarrierParcel.row (parcel: CarrierParcel) (shipment: Shipment): Parcel := {
  id = parcel.id,
  number = parcel.trackingNumber.getOr "",
  shipment = shipment.id,
  reference = shipment.orderNumber,
  status = parcel.status.code,
  message = parcel.status.message,
  updated = parcel.updatedAt
}

--| The parcels of a page, and for what doesn't read as the pages say, why.
def ShipmentPage.rows (page: ShipmentPage): List (Result Parcel Text) :=
  page.data.flatMap (match
    | Bad _ error => [Err "a shipment: ${error.shown}"]
    | Good shipment => shipment.parcels.map (match
      | Bad _ error => Err "a parcel of shipment ${shipment.id}: ${error.shown}"
      | Good parcel => Ok (parcel.row shipment)))

@[allow "unused-ability"] -- the laws for a loop in a sync are about this whole row
def keepRead: Result Parcel Text → {Client, Clock, Sql Shop, Fail, Throw r} Kept
  | Ok parcel => keep parcel
  | Err why => Passed why

@[allow "unused-ability"] -- as `keepRead`
def keepPage (rows: List (Result Parcel Text)): {Client, Clock, Sql Shop, Fail, Throw r} List Kept := rows.map keepRead

--| Saves a page that came, and goes on with `rest`, given the cursor of the next, if there is one.
def pageCame (rest: Option Text → {Client, Clock, Sql Shop, Fail, Throw r} Report)
    (answer: Result (ShipmentPage, Option Text) Text):
    {Client, Clock, Sql Shop, Fail, Throw r} Report :=
  match answer with
    | Err why => { kept = [], broke = Some why }
    | Ok (page, next) =>
      let kept := keepPage page.rows
      match next with
        | None => { kept, broke = None }
        | Some _ =>
          let others := rest next
          { others | kept = kept ++ others.kept }

--| Reads the pages from `cursor` on, `left` of them at most, and saves each before the next is asked for.
def pages (api: Origin) (after: Option Instant) (left: Nat) (cursor: Option Text):
    {Client, Clock, Sql Shop, Fail, Throw r} Report :=
  match left with
    | 0 => { kept = [], broke = Some "more pages than a sync reads" }
    | Succ left => pageCame (next => pages api after left next) (Sendcloud.page api after cursor)

--| Writes down when a sync that read every page began. The next one asks for what changed since.
@[allow "unused-ability"] -- the laws for a program that calls take a part that doesn't in this row, clock included
def finish (began: Instant) (report: Report): {Clock, Sql Shop, Fail, Throw r} Report := match report.broke with
  | Some _ => report
  | None =>
    match (Syncs.table.insertOrChange { id = 1, started = began }).save with
      | Ok _ => report
      | Err clash => Fail.fail "the time of the sync wasn't saved: ${clash}"

--| The pages advise to ask for a little more than what changed since, a minute say.
def overlap: Duration := Duration.ofMinutes 1

--| One sync, of `most` pages at most: every parcel that changed since the last one that read all its pages.
@[allow "split-transaction"] -- calls can't be in a transaction, and `keep` looks at each row again
def syncUpTo (most: Nat) (api: Origin): {Client, Clock, Sql Shop, Fail, Throw r} Report :=
  let began := Clock.now ()
  let last := lastSync.first.fetch
  finish began (pages api (last.map (last => last.started.minus overlap)) most None)

--| The carrier allows a thousand reads a minute, so a first sync of more parcels than this wants another way in.
def mostPages: Nat := 1000
