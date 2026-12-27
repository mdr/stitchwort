namespace Tracking.Carrier

-- Sendcloud's API v3, as its public pages describe it. Only what the shop needs of each answer is read.
import Std (Duration, Env, Fail, Http, Instant, Json, List, Option, Result, SafeNat, Secret, Spelling, Sql, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, RateLimit)
import Std.Http.Method (Get, Post)

--| A parcel's status word. These four are in the pages' examples; the full list is only given by a call,
--| `GET /parcels/statuses`, so any other word is kept as it came.
@[json, json.names "SCREAMING_SNAKE_CASE"]
type Standing =
  | Announcing
  | Announced
  | ReadyToSend
  | Cancelled
  | @[json.other] Other (word: Text)

def Standing.spelling: Spelling.Open Standing := Json.openSpelling Other cases

instance Standing.stored: Sql.Stored Standing := Standing.spelling.stored

@[json]
type State = { code: Standing, message: Text }

--| `tracking_number` is there once the parcel is announced.
@[json, json.names "snake_case"]
type CarrierParcel = {
  @[json.digits] id: Nat,
  status: State,
  trackingNumber: Option Text,
  updatedAt: Instant
}

@[json, json.names "snake_case"]
type Shipment = {
  id: Text,
  orderNumber: Option Text,
  parcels: List (Json.Tried CarrierParcel)
}

@[json]
type ShipmentPage = { data: List (Json.Tried Shipment) }

--| What a page is asked for by.
type Asking = { after: Option Instant, size: Option Text, cursor: Option Text }

def Sendcloud.shipments: Path Asking :=
  Path.of (after size cursor => { after, size, cursor })
    |> .at "shipments"
    |> .query .after (Hole.instant "updated_after")
    |> .query .size (Hole.text "page_size")
    |> .query .cursor (Hole.text "cursor")
    |> .path

--| The host the pages' `link` examples name. A program that reaches Sendcloud through a proxy, for TLS, still gets
--| links with this host in them.
def Sendcloud.panel: Origin := Origin.of "https://panel.sendcloud.sc"

--| The cursor in the address of the next page. Only the cursor is taken from it, so no other host is ever called.
def Sendcloud.cursorIn (api: Origin) (address: Text): Option Text := [api, Sendcloud.panel].findMap (origin =>
  let (_, query, _) <- origin.follow address
  (query.find (.fst == "cursor")).map .snd)

--| A page of the shipments that changed after a moment, and the cursor of the next.
def Sendcloud.page (api: Origin) (after: Option Instant) (cursor: Option Text):
    {Client} Result (ShipmentPage, Option Text) Text :=
  match Client.callWhole Get api Sendcloud.shipments
    { after, size = Some "100", cursor }
    (within := Duration.ofSeconds 20)
    (mostBody := 8 * 1048576) with
    | Err problem => Err problem.describe
    | Ok response =>
      match Client.reads "GET shipments" response ShipmentPage with
        | Err problem => Err problem.describe
        | Ok page =>
          match response.nextLink with
            | Err why => Err why
            | Ok None => Ok (page, None)
            | Ok (Some address) =>
              match Sendcloud.cursorIn api address with
                | None => Err "a next page with no cursor in its address"
                | Some next => Ok (page, Some next)

--| The client id and secret, and where they are changed for a token.
type Account = { login: Origin, id: Secret, secret: Secret }

def Account.fromEnv (): {Env, Fail} Account := {
  login = Origin.fromEnv "CARRIER_LOGIN_URL",
  id = (Secret.fromEnv "CARRIER_ID").orFail "CARRIER_ID: not set",
  secret = (Secret.fromEnv "CARRIER_SECRET").orFail "CARRIER_SECRET: not set"
}

@[json, json.names "snake_case"]
type Granted = { accessToken: Text, tokenType: Text, expiresIn: Option SafeNat }

def Account.token (account: Account) (): {Client} Result Http.Token Problem :=
  let granted <- Client.signedInBasic account.login account.id (password := account.secret) (() =>
    Client.call Post account.login
      (Path.from "oauth2" |> .at "token" |> .form)
      [("grant_type", "client_credentials"), ("scope", "api")]
      Granted)
  if granted.tokenType.toAsciiLower == "bearer" then
    Ok {
      secret = Secret.of granted.accessToken,
      lasts = granted.expiresIn.map (seconds => Duration.ofSeconds seconds.toNat)
    }
  else Err (Problem.BadCall "its token isn't a bearer token" "signing in")

--| The pages give 1000 reads a minute and name no `retry-after`, so one is believed if it is there.
def Sendcloud.limit: RateLimit := RateLimit.retryAfter.or (RateLimit.after (Duration.ofSeconds 5))
