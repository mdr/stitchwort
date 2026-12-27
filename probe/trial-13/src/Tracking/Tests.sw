namespace Tracking.Tests

import Std (
  Bool,
  Clock,
  Duration,
  Fail,
  Http,
  Instant,
  Json,
  List,
  Nat,
  Option,
  Result,
  Secret,
  Sql,
  State,
  Text,
  Throw
)
import Std.Http (Client, Origin, Request, Response, Status, Unanswered)
import Std.Sql.Way (Kept)
import Tracking.Api (Desk)
import Tracking.Carrier (Account, CarrierParcel, Sendcloud, Shipment, Standing)
import Tracking.Desk (all)
import Tracking.Service (respond)
import Tracking.Store (Shop)
import Tracking.Sync (Report, syncUpTo)

def noon: Instant := Instant.ofSeconds 1798286400

def api: Origin := Origin.of "http://carrier.internal/api/v3"

--| The first shipment that https://sendcloud.dev/api/v3/shipments/retrieve-shipments.md shows, shortened: the
--| addresses, items and measures are left out, and no value is changed.
def manualParcel: Text :=
  "{\"id\":383707309,\"status\":{\"code\":\"CANCELLED\",\"message\":\"Cancelled\"},\"tracking_number\":\"3SYZXG5051720\",\"tracking_numbers\":[{\"tracking_number\":\"3SYZXG5051720\"}],\"additional_carrier_data\":{\"awb_tracking_number\":null,\"box_number\":null},\"created_at\":\"2024-06-07T09:02:18.864105Z\",\"updated_at\":\"2024-06-07T09:32:22.804278Z\",\"announced_at\":\"2024-06-07T09:02:19.480225Z\"}"

def manualShipment: Text :=
  "{\"id\":\"XXX-Shipment-id\",\"order_number\":\"1234567890\",\"total_order_price\":{\"currency\":\"EUR\",\"value\":\"11.11\"},\"parcels\":[${manualParcel}]}"

def manualPage: Text := "{\"data\":[${manualShipment}]}"

--| The `link` header of the same page, without its line ends.
def manualLink: Text :=
  "<https://panel.sendcloud.sc/api/v3/shipments/?cursor=cj0xJnA9MjUzNTQyMzM3>; rel=\"prev\", <https://panel.sendcloud.sc/api/v3/shipments/?cursor=cD0yNTM1NDIyODI%3D>; rel=\"next\""

def parcel (id: Nat) (number code updated: Text): Text :=
  "{\"id\":${id},\"status\":{\"code\":\"${code}\",\"message\":\"m\"},\"tracking_number\":\"${number}\",\"updated_at\":\"${updated}\"}"

def pageOf (parcels: List Text): Response :=
  Http.okText "application/json" "{\"data\":[{\"id\":\"s1\",\"parcels\":[${Text.join parcels ','}]}]}"

def empty: Shop := { parcels = [], notes = [], syncs = [] }

--| A sync from this shop, with the calls answered in turn.
def syncOf (shop: Shop) (answers: Client.Answers): (Shop, Result Report Text) := Sql.onModel shop Kept (() =>
  Clock.fixed noon (() => Fail.toResult (() => Client.given answers (() => Throw.never (() => syncUpTo 10 api)))))

def early: Text := "2026-12-01T10:00:00Z"
def late: Text := "2026-12-01T11:00:00.5Z"

def one (response: Response): Client.Answers := _ _ => Ok response

test "the manual's page is read, and what we leave of it" :=
  let (shop, _) := syncOf empty (one (Http.okText "application/json" manualPage))
  shop.parcels.map (parcel => (parcel.id, parcel.number, parcel.reference, parcel.status))
    == [(383707309, "3SYZXG5051720", Some "1234567890", Cancelled)]

test "the keys of the manual's that we leave" :=
  Json.unread CarrierParcel manualParcel
    == Ok ["tracking_numbers", "additional_carrier_data", "created_at", "announced_at"]
    ∧ Json.unread Shipment manualShipment == Ok ["total_order_price", "parcels[] (read by hand)"]

test "the manual's link has a cursor, whichever host we call" :=
  match (Response.empty Status.ok).withHeader "link" manualLink |> .nextLink with
    | Ok (Some address) => Sendcloud.cursorIn api address == Some "cD0yNTM1NDIyODI="
    | _ => False

test "a status word the pages don't have is kept" :=
  let (shop, report) := syncOf empty (one (pageOf [parcel 1 "A1" "HELD_BY_CUSTOMS" early]))
  shop.parcels.map .status == [Other "HELD_BY_CUSTOMS"] ∧ report.map .broke == Ok None

test "two pages, each saved, and the second is asked for by the cursor" :=
  let first := (pageOf [parcel 1 "A1" "ANNOUNCED" early]).withHeader "link" manualLink
  let answers: Client.Answers := made call =>
    if made == 0 then Ok first
    else if call.request.query.any (part => part == ("cursor", "cD0yNTM1NDIyODI=")) then
      Ok (pageOf [parcel 2 "A2" "ANNOUNCED" early])
    else Err (Unanswered.NoAnswer "no cursor")
  let (shop, _) := syncOf empty answers
  shop.parcels.map .number |> .sort == ["A1", "A2"] ∧ shop.syncs == [{ id = 1, started = noon }]

test "a sync that breaks off keeps the first page, and the next begins where this one did" :=
  let first := (pageOf [parcel 1 "A1" "ANNOUNCED" early]).withHeader "link" manualLink
  let answers: Client.Answers := made _ => if made == 0 then Ok first else Err (Unanswered.NoAnswer "hung up")
  let (shop, report) := syncOf empty answers
  shop.parcels.length == 1 ∧ shop.syncs == [] ∧ (report.map .broke.isSome) == Ok True

test "what the database can't hold, and what doesn't read, is passed over with the reason" :=
  let (shop, report) :=
    syncOf empty
      (one
        (pageOf [
          parcel 1 "A\\u00001" "ANNOUNCED" early,
          parcel 9223372036854775808 "A2" "ANNOUNCED" early,
          "{\"id\":3}",
          parcel 4 "A4" "ANNOUNCED" early
        ]))
  shop.parcels.map .id == [4]
    ∧ report.map .passed
      == Ok
        ["parcel 1: CantHold \"parcels\" \"number\": a text with the character U+0000, which no database's text can hold",
          "parcel 9223372036854775808: CantHold \"parcels\" \"id\": a number outside `bigint`, which goes from -2^63 to 2^63 - 1",
          "a parcel of shipment s1: missing field \"status\""]

test "an older state doesn't replace a newer one" :=
  let (shop, _) := syncOf empty (one (pageOf [parcel 1 "A1" "CANCELLED" late, parcel 1 "A1" "ANNOUNCED" early]))
  shop.parcels.map .status == [Cancelled]

def account: Account := { login = Origin.of "http://login.internal", id = Secret.of "id", secret = Secret.of "secret" }

--| The carrier with its sign-in: a token is good once, then a 401, and the second page is refused once with a 429.
def carrierFake (asked: List Text) (request: Request): (Text, Response) :=
  let count := (what: Text) => (asked.filter (one => one == what)).length
  if request.path == ["oauth2", "token"] then
    if request.body.toText != Some "grant_type=client_credentials&scope=api" then
      ("bad", Response.empty Status.badRequest)
    else
      (
        "token",
        Http.okText "application/json"
          "{\"access_token\":\"t${count "token" + 1}\",\"expires_in\":3599,\"scope\":\"api\",\"token_type\":\"bearer\"}"
      )
  else if request.query.all (part => part.fst != "cursor") then
    ("first", (pageOf [parcel 1 "A1" "ANNOUNCED" early]).withHeader "link" manualLink)
  else if !(request.bearer.any (.same (Secret.of "t2"))) then ("stale", Response.empty Status.unauthorized)
  else if count "busy" == 0 then ("busy", Response.empty (Status.of 429))
  else ("second", pageOf [parcel 2 "A2" "ANNOUNCED" early])

test "a token that ran out is renewed, and a 429 waited for" :=
  let answers := State.run ([]: List Text) (() =>
    (Sql.onModel empty Kept (() =>
      Client.answeredBy
        (request =>
          let (what, response) := carrierFake (State.get ()) request
          State.modify (asked => asked ++ [what])
          response)
        (() =>
          Clock.fixed noon (() =>
            Client.signedInBy api account.token (() =>
              Client.waiting api Sendcloud.limit (() =>
                let report := Fail.toResult (() => Throw.never (() => syncUpTo 10 api))
                (report.map .saved, Clock.elapsed ()))))))).snd)
  answers == (["token", "first", "stale", "token", "busy", "second"], (Ok 2, Duration.ofSeconds 5))

--| The service on the model, called by the desk's own calls. The carrier's answers go inside the service, for a
--| program can have one `Client` only, and here that is the desk's.
def atDesk (shop: Shop) (answers: Client.Answers) (prog: Origin → {Client, Fail} a): (Shop, Result a Text) :=
  Sql.onModel shop Kept (() =>
    Fail.toResult (() =>
      Client.answeredBy
        (request => Clock.fixed noon (() => Client.given answers (() => Http.answer (respond 10 api) request)))
        (() => prog (Origin.of "http://parcels.internal"))))

test "the desk: a sync, a note, a sync with news, and the note is still there" :=
  let (first, _) := atDesk empty (one (pageOf [parcel 1 "A1" "ANNOUNCED" early])) (service =>
    let _ := Desk.sync.call service ()
    let _ := Desk.note.call service ("A1", { body = "rang the customer" })
    ())
  let (_, seen) := atDesk first (one (pageOf [parcel 1 "A1" "CANCELLED" late])) (service =>
    let _ := Desk.sync.call service ()
    match Desk.parcel.call service "A1" with
      | Ok (Ok found) => (found.parcel.status, found.notes.map .body)
      | _ => Fail.fail "not shown")
  seen == Ok (Cancelled, ["rang the customer"])

test "the desk: all the pages of a state, and a number nobody has" :=
  let many := (1 ..= 120).map (id => parcel id "N${id}" (if id % 2 == 0 then "CANCELLED" else "ANNOUNCED") early)
  let (_, seen) := atDesk empty (one (pageOf many)) (service =>
    let _ := Desk.sync.call service ()
    let unknown := match Desk.note.call service ("X", { body = "b" }) with
      | Ok (Err missing) => missing.noParcel
      | _ => "?"
    ((all service (Some Cancelled)).length, (all service None).length, unknown))
  seen == Ok (60, 120, "X")

test "the desk: a carrier that is down is a 503 that names no reason" :=
  let (_, seen) := atDesk empty (_ _ => Err (Unanswered.NotSent "connection refused")) (service =>
    match Desk.sync.call service () with
      | Ok _ => None
      | Err problem => problem.code)
  seen == Ok (Some "not_synced")

test "the same page twice leaves the shop as it was" :=
  let page :=
    one (pageOf [parcel 1 "A1" "CANCELLED" late, parcel 2 "A\\u00002" "ANNOUNCED" early, parcel 3 "A3" "NEW" early])
  let (once, _) := syncOf empty page
  let (twice, _) := syncOf once page
  twice.parcels == once.parcels ∧ once.parcels.length == 2
