-- Chapter 12: an API that gives out tokens which last an hour (OAuth 2, client credentials), called from a service.
import Std (
  Clock,
  Duration,
  Emit,
  Env,
  Fail,
  Http,
  IO,
  Instant,
  List,
  Net,
  Option,
  Result,
  SafeNat,
  Secret,
  Text,
  Throw
)
import Std.Http (ApiError, Client, Hole, Origin, Path, Problem, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)

-- begin account
--| What the API's owner gave us: an id and a secret, and where they are changed for a token.
type Account = { login: Origin, id: Secret, secret: Secret }

--| The answer to a sign-in. How long the token lasts is in seconds, and may be left out.
@[json, json.names "snake_case"]
type Granted = { accessToken: Text, tokenType: Text, expiresIn: Option SafeNat }

--| Changes the id and the secret for a token (RFC 6749, section 4.4).
def Account.token (account: Account) (): {Client} Result Http.Token Problem :=
  let granted <- Client.signedInBasic account.login account.id (password := account.secret) (() =>
    Client.call Post account.login
      (Path.from "oauth" |> .at "token" |> .form)
      [("grant_type", "client_credentials")]
      Granted)
  if granted.tokenType.toAsciiLower == "bearer" then
    Ok {
      secret = Secret.of granted.accessToken,
      lasts = granted.expiresIn.map (seconds => Duration.ofSeconds seconds.toNat)
    }
  else Err (Problem.BadCall "its token isn't a bearer token" "signing in")
-- end account

-- begin service
@[json]
type Depot = { name: Text, parcels: SafeNat }

def Api.depot: Path Text := Path.from "depots" |> .hole (Hole.text "name")

--| How many parcels wait at a depot, by asking the carrier.
def waiting (carrier: Origin) (name: Text): {Client, Fail, Throw ApiError} Response :=
  match Client.call Get carrier Api.depot name Depot with
    | Ok depot => Http.ok depot.parcels
    | Err problem =>
      if problem.isOutage then Http.refuse Status.serviceUnavailable "no_answer" problem.describe else problem.fail

def respond (carrier: Origin) (request: Request): {Client, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.on Get (Path.from "waiting" |> .hole (Hole.text "depot")) (waiting carrier)] request
-- end service

-- begin main
def Account.fromEnv (): {Env, Fail} Account := {
  login = Origin.fromEnv "LOGIN_URL",
  id = (Secret.fromEnv "CARRIER_ID").orFail "CARRIER_ID: not set",
  secret = (Secret.fromEnv "CARRIER_SECRET").orFail "CARRIER_SECRET: not set"
}

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Clock.real (() =>
    Env.real (() =>
      let carrier := Origin.fromEnv "CARRIER_URL"
      let account := Account.fromEnv ()
      Client.overNet (() => Client.signedInBy carrier account.token (() => Http.serveWith (respond carrier))))))
-- end main

-- begin tests
def carrier: Origin := Origin.of "http://carrier.internal/v1"

def account: Account :=
  { login = Origin.of "http://login.internal", id = Secret.of "s6BhdRkqt3", secret = Secret.of "gX1fBat3bV" }

--| The carrier and its sign-in, as its manual shows them. Each request it gets is emitted, as a line.
def Carrier.fake (request: Request): {Emit Text} Response :=
  Emit.emit (Text.join request.path '/')
  let ours := request.headers.get "authorization"
  if request.path == ["oauth", "token"] then
    -- The header is the RFC's own example.
    if ours == Some "Basic czZCaGRSa3F0MzpnWDFmQmF0M2JW"
      ∧ request.body.toText == Some "grant_type=client_credentials" then
      Http.okText "application/json"
          "{\"access_token\":\"2YotnFZFEjr1zCsicMWpAA\",\"token_type\":\"Bearer\",\"expires_in\":3600}"
    else Response.empty Status.unauthorized
  else if ours == Some "Bearer 2YotnFZFEjr1zCsicMWpAA" then
    Http.okText "application/json" "{\"name\":\"leith\",\"parcels\":12}"
  else Response.empty Status.unauthorized

--| Asks our service after each of these pauses, and gives the requests that the carrier got, and our answers.
def asked (account: Account) (pauses: List Duration): (List Text, List Text) := Emit.toListIn (() =>
  Client.answeredBy Carrier.fake (() =>
    Clock.fixed (Instant.ofSeconds 0) (() =>
      Client.signedInBy carrier account.token (() =>
        pauses.map (pause =>
          Clock.pause pause
          (Http.answer (respond carrier) (Http.Test.get "/waiting/leith")).body.toTextLossy)))))

test "two requests, and one sign-in" :=
  let atOnce := Duration.ofSeconds 0
  asked account [atOnce, atOnce] == (["oauth/token", "depots/leith", "depots/leith"], ["12", "12"])

test "an hour later the token is fetched again, before the call and not after a 401" :=
  (asked account [Duration.ofSeconds 0, Duration.ofHours 1]).fst
    == ["oauth/token", "depots/leith", "oauth/token", "depots/leith"]

test "a wrong secret: no call to the carrier" :=
  (asked { account | secret = Secret.of "wrong" } [Duration.ofSeconds 0]).fst == ["oauth/token"]
-- end tests
