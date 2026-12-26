-- The prototype behind docs/proposals/endpoint-headers.md (SW-8646): a
-- header as part of a path, so that an endpoint, a route alone and a call
-- alone all have it. The first part stands in for what std would hold.
-- Run: stitchwort test docs/proposals/endpoint-headers/endpoint-headers.sw

import Std (Eq, Http, Json, Option)
import Std.Http (ApiError, Client, Endpoint, Origin, Path, Request, Route, Status)
import Std.Http.Fit (Fits, NoFit)
import Std.Http.Method (Post)
import Std.Http.Problem (Refused)

-- What std would hold

--| Text that a header can carry and its reader gets back as it was: one or
--| more printed ASCII characters, with no space at either end.
def HeaderText.fine (text: Text): Bool :=
  text != "" ∧ text.all (char => 32 ≤ char.toNat ∧ char.toNat < 127) ∧ text.trim == text

type HeaderText = { text: Text, clean: HeaderText.fine text = True }

def HeaderText.of (text: Text) [auto clean: HeaderText.fine text = True]: HeaderText := { text, clean }

def HeaderText.parse (text: Text): Option HeaderText :=
  if clean: HeaderText.fine text = True then Some { text, clean } else None

--| How a header of this name is read as an `a` and written from one. What
--| it writes can always be sent: `show` gives a [`HeaderText`].
type HeaderHole (a: Type) = {
  name: Text,
  expects: Text,
  read: Text → Option a,
  show: a → HeaderText
}

def HeaderHole.text (name: Text): HeaderHole HeaderText :=
  { name, expects = "printed ASCII text", read = HeaderText.parse, show = text => text }

--| The hole, for a type of the program's own round what it holds.
def HeaderHole.as (hole: HeaderHole a) (wrap: a → b) (unwrap: b → a): HeaderHole b :=
  { name = hole.name, expects = hole.expects, read = text => (hole.read text).map wrap, show = hole.show ∘ unwrap }

def HeaderHole.refusal (hole: HeaderHole a) (why: Text): ApiError :=
  { status = Status.badRequest, code = "bad_header", message = "${hole.name}: ${why}", details = JObject [] }

--| Read once the address has ended, as a query is, so another route's
--| address is never refused for its headers. One header, no fewer.
def HeaderHole.reads (hole: HeaderHole a) (request: Request): (segments: List Text) → Http.Fit (a, List Text)
  | [_, .._] => NoFit
  | [] =>
    match request.headers.getAll hole.name with
      | [text] =>
        match hole.read text with
          | Some value => Fits (value, [])
          | None => Http.Fit.Refused (hole.refusal "expected ${hole.expects}")
      | [] => Http.Fit.Refused (hole.refusal "this needs the header")
      | _ => Http.Fit.Refused (hole.refusal "expected the header once")

theorem HeaderHole.readsRefusesBadly ∀ (hole: HeaderHole a) (request: Request) (segments: List Text) (error: ApiError)
    (refused: hole.reads request segments = Http.Fit.Refused error):
    error.status = Status.badRequest :=
  match segments, refused with
    | [_, .._], refused => cases
    | [], refused =>
      match request.headers.getAll hole.name, refused with
        | [], refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)
        | [_, _, .._], refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)
        | [text], refused =>
          match hole.read text, refused with
            | Some _, refused => cases
            | None, refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)

--| The path with a header that a request must have: `Path a` becomes `Path (a, b)`.
def headed (path: Path a) (hole: HeaderHole b): Path (a, b) :=
  let part: Path b := {
    shape = [],
    queryHoles = [],
    bodyKind = None,
    read = hole.reads,
    refusesBadly = HeaderHole.readsRefusesBadly hole,
    print = value request =>
      { request |
        headers = { entries = request.headers.entries ++ (Http.Header.parse hole.name (hole.show value).text).toList }
      }
  }
  Http.Path.join path part (left right => (left, right)) (pair => pair)

-- What a program writes

type OrderKey = new HeaderText

def OrderKey.hole: HeaderHole OrderKey := HeaderHole.text "idempotency-key" |> .as OrderKey (.value)

@[json]
type Order = { bike: Text }

@[json]
type Booked = { number: Text }

def Shop.book: Endpoint ((Text, OrderKey), Order) Booked :=
  Endpoint.on Post
    (headed (Path.from "shops" |> .hole (Http.Hole.text "shop")) OrderKey.hole |> .body Order)
    Booked
    (status := Status.created)

def booked: (asked: ((Text, OrderKey), Order)) → Booked
  | ((shop, key), order) => { number = "${shop}/${key.value.text}/${order.bike}" }

def shop: Origin := Origin.of "http://shop.example"

--| Both sides from the endpoint.
def both (key: Text): Text := match HeaderText.parse key with
  | None => "a key that no header can hold: our own caller's mistake"
  | Some sendable =>
    match Client.answeredBy (Http.Routes.answer [Route.serving Shop.book booked]) (() =>
      Shop.book.call shop (("leith", OrderKey sendable), { bike = "tandem" })) with
      | Ok booked => booked.number
      | Err problem => problem.describe

test "both sides: the handler is given the key that the caller gave" := both "k-1" == "leith/k-1/tandem"

test "a value that no header can hold is refused where the key is made, and nothing is sent" :=
  [both "k\n1", both "", both " k"].all (.startsWith "a key that no header can hold")

--| A caller that knows nothing of the endpoint: JSON and headers by hand.
def byHand (headers: List (Text, Text)): Text :=
  let path := Path.from "shops" |> .at "leith" |> .body Order
  match Client.answeredBy (Http.Routes.answer [Route.serving Shop.book booked]) (() =>
    Client.sent {
      to = shop,
      request = headers.foldLeft (Http.Request.printed Post path { bike = "tandem" }) (request header =>
        { request |
          headers = { entries = request.headers.entries ++ (Http.Header.parse header.fst header.snd).toList }
        })
    }) with
    | Ok response => response.body.toTextLossy
    | Err (Refused response _) => "${response.status.code} ${response.body.toTextLossy}"
    | Err problem => problem.describe

test "the service alone: a stranger's request, with the header, without it, twice, and with one it can't read" :=
  [
    byHand [("Idempotency-Key", "k-1")],
    byHand [],
    byHand [("idempotency-key", "a"), ("idempotency-key", "b")],
    byHand [("idempotency-key", "é")]
  ]
    == ["{\"number\":\"leith/k-1/tandem\"}",
      "400 {\"code\":\"bad_header\",\"message\":\"idempotency-key: this needs the header\"}",
      "400 {\"code\":\"bad_header\",\"message\":\"idempotency-key: expected the header once\"}",
      "400 {\"code\":\"bad_header\",\"message\":\"idempotency-key: expected printed ASCII text\"}"]

test "the client alone: Client.call with the path, and no endpoint" :=
  let seen := (request: Request) =>
    Http.okText "application/json" "\"${(request.headers.get "idempotency-key").getOr "none"}\""
  match Client.answeredBy seen (() =>
    Client.call Post shop Shop.book.path (("leith", OrderKey (HeaderText.of "k-1")), { bike = "tandem" }) Text) with
    | Ok key => key == "k-1"
    | Err _ => False

test "as the library stands, a header given at the call takes the typed one's place" :=
  match Client.answeredBy (Http.Routes.answer [Route.serving Shop.book booked]) (() =>
    Shop.book.call shop
      (("leith", OrderKey (HeaderText.of "k-1")), { bike = "tandem" })
      (headers := [("idempotency-key", "k-2")])) with
    | Ok booked => booked.number == "leith/k-2/tandem"
    | Err _ => False
