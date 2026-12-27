namespace Tracking.Service

import Std (Clock, Duration, Entropy, Env, Fail, Http, IO, Instant, Json, List, Nat, Net, Option, Postgres)
import Std (Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Origin, Request, Response, Route, Status)
import Tracking.Api (Desk, Line, Listing, NewNote, NoParcel, Remark, Shown, Synced, Wanted)
import Tracking.Carrier (Account, Sendcloud)
import Tracking.Schema (Schema)
import Tracking.Store (Note, Notes, Parcel, Parcels, Shop, Tables, notesOn, parcelByNumber)
import Tracking.Sync (Report, mostPages, syncUpTo)

def Parcel.line (parcel: Parcel): Line :=
  { number = parcel.number, status = parcel.status, message = parcel.message, updated = parcel.updated }

def Note.remark (note: Note): Remark := { body = note.body, written = note.written }

def answered (report: Report): {Fail, Throw ApiError} Synced := match report.broke with
  | Some why =>
    let error: ApiError := {
      status = Status.serviceUnavailable,
      code = "not_synced",
      message = "the carrier's list could not be read to its end",
      details = Json.JNull,
      reason = Some why
    }
    Throw.throw (error.withHeaders [("retry-after", "60")])
  | None => { saved = report.saved, passedOver = report.passed }

def synced (most: Nat) (api: Origin): {Client, Clock, Sql Shop, Fail, Throw ApiError} Synced :=
  answered (syncUpTo most api)

def pageSize: Nat := 50

def Wanted.parcels (wanted: Wanted): Sql.Ordered Shop Parcel Parcel :=
  Parcels.table.all
    |> .whereGiven .status Sql.is wanted.status
    |> .ordered (Sql.descending .updated)
    |> .thenBy (Sql.descending .id)

@[allow "unused-ability"] -- as `keepNewer`
def listed (wanted: Wanted): {Clock, Sql Shop, Fail, Throw ApiError} Listing :=
  let parcels := wanted.parcels
  let Some rest := parcels.afterGiven wanted.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let next := match page.last with
    | Some last if found.length > pageSize => Some (parcels.cursor last)
    | _ => None
  { parcels = page.map .line, next }

@[allow "unused-ability"] -- as `keepNewer`
def shown (number: Text): {Clock, Sql Shop, Fail, Throw ApiError} Result Shown NoParcel :=
  Sql.transaction (busy := Http.busy) (() =>
    match (parcelByNumber number).first.fetch with
      | None => Err { noParcel = number }
      | Some parcel =>
        Ok { parcel = parcel.line, reference = parcel.reference, notes = (notesOn parcel.id).fetch.map .remark })

def noting (parcel: Nat) (body: Text) (now: Instant): Sql.Add Shop :=
  Notes.table.add (id => { id, parcel, body, written = now })

def noted (number: Text) (new: NewNote): {Clock, Sql Shop, Fail, Throw ApiError} Result Remark NoParcel :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    match (parcelByNumber number).first.fetch with
      | None => Err { noParcel = number }
      | Some parcel =>
        match (noting parcel.id new.body now).save with
          | Ok _ => Ok { body = new.body, written = now }
          | Err _ => Http.refuse Status.unprocessable "not_saved" "the note could not be saved")

--| `most` is how many pages a sync reads.
def respond (most: Nat) (api: Origin) (request: Request): {Client, Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.serving Desk.sync (() => synced most api),
      Route.serving Desk.parcels listed,
      Route.serving Desk.parcel shown,
      Route.serving Desk.note ((number, new) => noted number new)
    ]
    request

def onHost (prog: Origin → {Client, Env, Clock, Sql Shop, IO, Fail, Partial} ()): {IO, Fail, Partial} () :=
  Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Env.real (() =>
          let api := Origin.fromEnv "CARRIER_URL"
          let account := Account.fromEnv ()
          let database := Postgres.Settings.fromEnv "SHOP_DB"
          Sql.overPostgres database Schema.current (tables := Tables.all) (() =>
            Client.overNet (() => Client.signedInBy api account.token (() => prog api)))))))

def number (name fallback: Text): {Env, Fail} Nat :=
  ((Env.getOr name fallback).toNat).orFail "${name}: expected a number"

--| The service. It answers one caller at a time, so it doesn't wait where the carrier says to: the sync is a 503.
def serve (): {IO, Fail, Partial} () :=
  onHost (api => Http.serveWith (port := number "PORT" "8080") (respond mostPages api))

--| One sync, with a line for the log for each thing that went wrong.
def round (api: Origin): {Client, Clock, Sql Shop, IO} () :=
  match Fail.toResult (() => Throw.never (() => syncUpTo mostPages api)) with
    | Err why => IO.printError "sync: ${why}"
    | Ok report =>
      report.passed.forEach (why => IO.printError "sync: passed over ${why}")
      match report.broke with
        | Some why => IO.printError "sync: broke off, ${report.saved} saved: ${why}"
        | None => IO.printError "sync: ${report.saved} saved"

def rounds (api: Origin) (every: Duration): {Client, Clock, Sql Shop, IO, Partial} () :=
  round api
  Clock.pause every
  rounds api every

def work (): {IO, Fail, Partial} () := onHost (api =>
  let every := Duration.ofSeconds (number "SYNC_SECONDS" "300")
  Client.waiting api Sendcloud.limit (() => rounds api every))

--| `-- serve` and `-- work`, two programs over one database.
def main (): {IO, Fail, Partial} () := match IO.args () with
  | ["serve"] => serve ()
  | ["work"] => work ()
  | _ => Fail.fail "say `serve` or `work`"
