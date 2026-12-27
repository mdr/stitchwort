-- Both sides of the service with no network: the carrier as its manual shows it, and as it is when it's down.
namespace Parcels.Tests
import Parcels.Carrier (..)
import Parcels.Desk (Order, respond)
import Std (Clock, Date, Duration, Http, Instant, Json, List, Net, SafeNat, Secret, Text, Throw)
import Std.Http (Client, Origin, Request, Response, Status, Unanswered)
import Std.Http.Method (Delete, Get, Post)
import Std.Net.Step (HangsUp, Says)

def carrier: Origin := Origin.of "http://carrier.example/v1"

def key: Secret := Secret.of "k3y-not-to-be-seen"

def shipment (id status created: Text): Text :=
  "{\"id\":\"${id}\",\"status\":\"${status}\",\"created_at\":\"${created}\",\"weight_grams\":500,\"service_level\":\"economy\",\"delivered_at\":null,\"destination\":{\"postal_code\":\"IV1 4AA\",\"country\":\"GB\"},\"carrier_notes\":[]}"

def json (status: Status) (text: Text): Response := Response.ofText status "application/json" text

def error (status: Status) (code: Text): Response :=
  json status "{\"error\":{\"code\":\"${code}\",\"message\":\"The most is 30 kg\",\"request_id\":\"req_1\"}}"

--| The carrier, from its manual.
def pretend (request: Request): Response :=
  if request.headers.get "x-api-key" != Some "k3y-not-to-be-seen" then error Status.unauthorized "bad_key"
  else
    match (request.method, request.path) with
      | (Get, ["shipments", "shp_001"]) => json Status.ok (shipment "shp_001" "in_transit" "2026-12-02T09:30:00Z")
      | (Get, ["shipments", "shp_004"]) => json Status.ok (shipment "shp_004" "held_at_customs" "2026-12-02T09:30:00Z")
      | (Get, ["shipments", "shp_busy"]) => (error Status.tooManyRequests "rate_limited").withHeader "retry-after" "7"
      | (Get, ["shipments", "shp_odd"]) => json Status.ok "{\"id\":\"shp_odd\"}"
      | (Get, ["shipments", "shp_html"]) => Response.ofText Status.badGateway "text/html" "<html>"
      | (Get, ["shipments"]) =>
        if request.query == [("q", "a+b")] then
          (json Status.ok
            "{\"object\":\"list\",\"data\":[${shipment "shp_1" "in_transit" "2026-12-02T09:30:00Z"}],\"has_more\":true}")
            |> .withHeader "link" "<http://carrier.example/v1/shipments?q=a+b&cursor=10>; rel=\"next\""
        else if request.query == [("q", "a+b"), ("cursor", "10")] then
          json Status.ok
            "{\"object\":\"list\",\"data\":[${shipment "shp_2" "in_transit" "2026-12-25T09:30:00Z"}],\"has_more\":false}"
        else error Status.badRequest "bad_query"
      | (Post, ["shipments"]) =>
        match Throw.toResult (() => request.json Booking) with
          | Err _ => error Status.badRequest "bad_body"
          | Ok booking =>
            if booking.grams.toNat > 30000 then error Status.unprocessable "too_heavy"
            else
              match request.headers.get "idempotency-key" with
                | Some _ => json Status.created (shipment "shp_9" "label_created" "2026-12-26T09:30:00Z")
                | None => error Status.badRequest "no_key"
      | (Delete, ["shipments", "shp_9"]) => Http.noContent
      | (Delete, ["shipments", _]) => error Status.conflict "already_sent"
      | _ => error Status.notFound "no_such_shipment"

def noon: Instant := Instant.at (Date.of 2026 12 26) 12 0 0

--| What the desk answers, on 26 December, with the carrier as in its manual.
def asked (request: Request): Response := Clock.fixed noon (() =>
  Client.answeredBy pretend (() => calling carrier key (() => Http.answer (respond carrier) request)))

def body (request: Request): Text := (asked request).body.toTextLossy

def heavy (grams: SafeNat): Order := { reference = "order-1", grams, postcode = "IV27 4AA" }

test "a parcel in our words, and a state we don't know" :=
  [body (Http.Test.get "/parcels/shp_001"), body (Http.Test.get "/parcels/shp_004")]
    == ["{\"number\":\"shp_001\",\"state\":\"On its way\"}", "{\"number\":\"shp_004\",\"state\":\"With the carrier\"}"]

test "each trouble has its status" :=
  [
    asked (Http.Test.get "/parcels/shp_nope"),
    asked (Http.Test.get "/parcels/shp_busy"),
    asked (Http.Test.get "/parcels/shp_odd"),
    asked (Http.Test.get "/parcels/shp_html"),
    asked (Http.Test.to Delete Parcels.Desk.Paths.parcel "shp_9"),
    asked (Http.Test.to Delete Parcels.Desk.Paths.parcel "shp_001"),
    asked (Http.Test.post "/parcels" (heavy 500)),
    asked (Http.Test.post "/parcels" (heavy 40000)),
    asked (Http.Test.post "/parcels" { heavy 500 | reference = "a\nb" })
  ].map
    (.status.code)
    == [404, 503, 500, 503, 204, 409, 201, 422, 422]

test "too often says when to ask again" :=
  (asked (Http.Test.get "/parcels/shp_busy")).headers.get "retry-after" == Some "7"

test "both pages are read, and only the old parcel is late" :=
  body (Http.Test.get "/late?place=a%2Bb")
    == "{\"late\":[{\"number\":\"shp_1\",\"postcode\":\"IV1 4AA\",\"state\":\"On its way\",\"daysOld\":24}],\"complete\":true}"

test "a list cut short says so" :=
  match Client.answeredBy pretend (() => calling carrier key (() => parcels carrier "a+b" (most := 1))) with
    | Ok listing => listing.parcels.length == 1 ∧ ¬listing.complete
    | Err _ => False

test "the carrier down" :=
  match Client.failing (Unanswered.NotSent "connection refused") (() => parcel carrier "shp_001") with
    | Err (Down False why) => why == "GET http://carrier.example/v1/shipments/shp_001: not sent: connection refused"
    | _ => False

--| The whole desk on a scripted network, asked once for a parcel.
def served (them: List Net.Step) (faults: Net.Faults := Net.Faults.none): {Partial} Http.Test.Served :=
  let caller := [Says (Http.Test.get "/parcels/shp_001").toBytes, HangsUp]
  Http.Test.scripted (if faults.connect.isEmpty then [caller, them] else [caller]) (faults := faults) (() =>
    Client.overNet (() =>
      calling carrier key (() => Http.Test.serve (request => Clock.fixed noon (() => respond carrier request)))))

test "the carrier silent or refusing the connection is a 503, and the key is in no line" :=
  let silent := served []
  let down := served [] (faults := { Net.Faults.none | connect = [Net.Error.Refused] })
  [silent, down].map .statuses == [["HTTP/1.1 503 Service Unavailable"], ["HTTP/1.1 503 Service Unavailable"]]
    ∧ silent.elapsed == Duration.ofSeconds 2
    ∧ silent.called.all (.heard.contains "x-api-key: k3y-not-to-be-seen")
    ∧ ¬[silent, down].any (ran => ran.lines.any (.contains "k3y"))
    ∧ ¬[silent, down].any (ran => ran.callers.any (.heard.contains "k3y"))

test "another program of ours asks the desk, which asks the carrier" :=
  match Client.answeredBy asked (() => Parcels.Desk.Desk.look.call (Origin.of "http://desk.internal") "shp_001") with
    | Ok shown => shown.state == "On its way"
    | Err _ => False
