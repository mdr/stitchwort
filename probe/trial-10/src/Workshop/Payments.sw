namespace Workshop.Payments

--| The payment API, as its manual describes it.
import Std (Bytes, Crypto, Duration, Http, Instant, Json, List, Map, Nat, Option, Result, SafeNat, Secret, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, Request, Unfinished)
import Std.Http.Method (Get, Post)

--| How a payment stands. The API may add words.
@[json, json.names "snake_case"]
type Status =
  | Succeeded
  | Processing
  | Failed
  | @[json.other] Other (word: Text)

@[json]
type Payment = {
  id: Text,
  amount: SafeNat,
  currency: Text,
  status: Status,
  @[json.as Json.seconds] created: Instant,
  metadata: Map Text Text
}

@[json]
type NewPayment = {
  amount: SafeNat,
  currency: Text,
  source: Text,
  metadata: Map Text Text
}

@[json]
type NewRefund = { payment: Text, amount: SafeNat }

@[json]
type Refund = { id: Text, payment: Text, amount: SafeNat, status: Status }

@[json]
type Fault = {
  @[json.name "type"] kind: Text,
  code: Option Text,
  message: Text
}

--| What the API says when it refuses.
@[json]
type Refusal = { error: Fault }

@[json, json.names "snake_case"]
type Page = { data: List Payment, hasMore: Bool }

type Listed = { after: Option Text, limit: Option Nat }

def Paths.payments: Path NewPayment := Path.from "v1" |> .at "payments" |> .body NewPayment
def Paths.refunds: Path NewRefund := Path.from "v1" |> .at "refunds" |> .body NewRefund

def Paths.listed: Path Listed :=
  Path.of (after limit => { after, limit })
    |> .at "v1"
    |> .at "payments"
    |> .query .after (Hole.text "starting_after")
    |> .query .limit (Hole.nat "limit")
    |> .path

--| How long one call may take: well under the server's 8 seconds for a clean stop.
def limit: Duration := Duration.ofSeconds 3

--| The key of a booking's deposit, and so what makes asking twice harmless: it
--| comes from the booking's number, which the database has before we ask.
def depositKey (booking: Nat): Text := "deposit-${booking}"

def refundKey (booking: Nat): Text := "refund-${booking}"

--| Asks for a payment, once however often it is asked with the same key.
def ask (api: Origin) (key: Text) (new: NewPayment): {Client} Result Payment Problem :=
  Client.call Post api Paths.payments new Payment (within := limit) (headers := [("idempotency-key", key)])

--| How a payment that we know the number of stands now.
def lookUp (api: Origin) (id: Text): {Client} Result Payment Problem :=
  Client.call Get api (Path.from "v1" |> .at "payments" |> .hole (Hole.text "id")) id Payment (within := limit)

def refund (api: Origin) (key: Text) (new: NewRefund): {Client} Result Refund Problem :=
  Client.call Post api Paths.refunds new Refund (within := limit) (headers := [("idempotency-key", key)])

--| Every payment the API has, the newest first.
def all (api: Origin) (perPage: Nat := 100): {Client} Result (List Payment) (Unfinished Payment) :=
  Client.pages
    (most := 100)
    (after => Client.call Get api Paths.listed { after, limit = Some perPage } Page (within := limit))
    (.data)
    (page => if page.hasMore then page.data.last.map .id else None)

--| An event as the API sends it to us. Its object is read only for the kinds we know.
@[json]
type EventData = { object: Json }

@[json]
type Event = {
  id: Text,
  @[json.name "type"] kind: Text,
  @[json.as Json.seconds] created: Instant,
  data: EventData
}

--| How old an event's signature may be.
def tolerance: Duration := Duration.ofMinutes 5

--| Whether the API signed this body: `t=1680800504,v1=HEX`, the HMAC of the time, a dot and the body.
def signed (key: Secret) (now: Instant) (header: Text) (body: Bytes): Bool :=
  let parts := header.split ',' |> .filterMap (.splitOnce "=")
  let found := parts.find (.fst == "t") |> .flatMap (part => part.snd.toNat.map (seconds => (part.snd, seconds)))
  match found with
    | None => False
    | Some (written, seconds) =>
      let at := Instant.ofSeconds seconds.toInt
      let want := Crypto.hex (Crypto.hmacSha256 key.reveal.utf8 (("${written}.".utf8).append body))
      let fresh := now.since at ≤ tolerance ∧ at.since now ≤ tolerance
      fresh ∧ parts.any (part => part.fst == "v1" ∧ Crypto.sameBytes part.snd.utf8 want.utf8)
