-- Cobalt Pay's API, as far as the desk uses it: company-api.md.
namespace Desk.Cobalt

import Std (Clock, Duration, Env, Fail, Http, Instant, Int, Json, List, Nat, Option, Rat, Result, SafeNat, Secret, Text)
import Std.Http (Client, Hole, Origin, Path, Problem, RateLimit, Status, Unfinished)
import Std.Http.Method (Get, Post)

--| An amount in pence. Cobalt writes pounds, as text or, on old refunds, as a number.
type Pence = new Nat

def Pence.ofPounds (pounds: Rat): Option Pence :=
  let pence := pounds * 100
  if pence.isInteger ∧ 0 ≤ pence then Some (Pence pence.num.natAbs) else None

instance Pence.json: Json.Codec Pence :=
  Json.Codec.viaExplained (pence => Json.JText ((pence.value.toRat / 100).toDecimalText 2)) (json =>
    let written := match json with
      | Json.JText text => Some text
      | Json.JNumber number => Some number.toText
      | _ => None
    match written.flatMap Rat.ofText |> .flatMap Pence.ofPounds with
      | Some pence => Ok pence
      | None => Json.mismatch "an amount in pounds such as \"24.50\"" json)

--| A customer's id. Cobalt sends the id, or the whole customer.
type CustomerId = new Text

@[json]
type HasId = { id: Text }

instance CustomerId.json: Json.Codec CustomerId :=
  Json.Codec.viaExplained (customer => Json.JText customer.value) (match
    | Json.JText id => Ok (CustomerId id)
    | json => (Json.decode json: Result HasId Json.Error).map (found => CustomerId found.id))

@[json, json.names "snake_case"]
type RefundStatus =
  | Pending
  | Succeeded
  | Failed
  | @[json.other] Other (word: Text)

def RefundStatus.word: RefundStatus → Text
  | Pending => "pending"
  | Succeeded => "succeeded"
  | Failed => "failed"
  | Other word => word

@[json]
type Refund = {
  id: Text,
  payment: Text,
  amount: Pence,
  customer: Option CustomerId,
  status: RefundStatus,
  reference: Option Text,
  @[json.as Json.seconds] created: Instant
}

@[json, json.names "snake_case"]
type RefundPage = { data: List (Json.Tried Refund), nextCursor: Option Text }

@[json, json.names "snake_case"]
type Token = { accessToken: Text, expiresIn: SafeNat }

def refundsPath: Path (Option Text) := Path.from "v1" |> .at "refunds" |> .query (Hole.text "cursor")
--| The desk's account at the company.
type Account = { api: Origin, id: Text, secret: Secret }

def Account.fromEnv (): {Env, Fail} Account := {
  api = Origin.fromEnv "COBALT_URL",
  id = (Env.get "COBALT_ID").orFail "COBALT_ID: not set",
  secret = (Secret.fromEnv "COBALT_SECRET").orFail "COBALT_SECRET: not set"
}

--| A new token, if the company gives one.
def Account.token (account: Account) (): {Client} Option Secret :=
  let fields := [
    ("grant_type", "client_credentials"),
    ("client_id", account.id),
    ("client_secret", account.secret.reveal)
  ]
  (Client.call Post account.api (Path.from "oauth" |> .at "token" |> .form) fields Token).toOption.map (token =>
    Secret.of token.accessToken)

--| Runs `prog` signed in, and patient where the company says to wait. There is no token until the first 401.
def Account.calling (account: Account) (prog: () → {Client, Clock | e} a): {Client, Clock | e} a :=
  Client.waiting account.api RateLimit.retryAfter (longest := Duration.ofSeconds 5) (() =>
    Client.signedIn account.api (Secret.of "none-yet") (renew := account.token) prog)

--| Every refund the company has, a page at a time.
def Account.refunds (account: Account) (): {Client} Result (Json.Sifted Refund) (Unfinished (Json.Tried Refund)) :=
  let page := (cursor: Option Text) => Client.call Get account.api refundsPath cursor RefundPage
  (Client.pages (most := 100) page (.data) (.nextCursor)).map Json.sift

--| Asks for money to go back. However often it is asked with one key, it is one refund.
def Account.refund (account: Account) (key payment reference: Text) (pence: Nat): {Client} Result Refund Problem :=
  Client.call Post account.api
    (Path.from "v1" |> .at "refunds" |> .form)
    [("payment", payment), ("amount", "${pence}"), ("reference", reference)]
    Refund
    (within := Duration.ofSeconds 3)
    (headers := [("idempotency-key", key)])
