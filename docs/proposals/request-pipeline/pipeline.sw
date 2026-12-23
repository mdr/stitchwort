-- A service that computes: a JSON request in, a price for a parcel out, with
-- everything that wraps a request written as a handler. layered.sw's shape
-- (a controller over a service that knows nothing of HTTP), without a database
-- or a courier to call. Checks and runs today.
namespace Quotes

import Std (Empty, IO, Fail, List, Map, Nat, Option, Show, State, Text)

-- JSON and HTTP: what libraries would give (as in layered.sw)

type Json =
  | JNull
  | JNumber (number: Nat)
  | JText (text: Text)
  | JObject (fields: List (Text, Json))

def Json.render: Json → Text
  | JNull => "null"
  | JNumber n => "${n}"
  | JText t => "\"${t}\""
  | JObject fields => "{" ++ (Json.renderFields fields |> Text.join ',') ++ "}"

def Json.renderFields: List (Text, Json) → List Text
  | [] => []
  | [(name, value), ..rest] => ["\"${name}\":" ++ Json.render value, ..Json.renderFields rest]

def Json.field (json: Json) (name: Text): {Fail} Json := match json with
  | JObject fields => (fields.lookup name).orFail "missing field '${name}'"
  | _ => Fail.fail "expected an object"

def Json.asNat: Json → {Fail} Nat
  | JNumber n => n
  | _ => Fail.fail "expected a number"

def Json.asText: Json → {Fail} Text
  | JText t => t
  | _ => Fail.fail "expected text"

type Method = | Get | Post

type Request = {
  method: Method,
  path: List Text,
  headers: List (Text, Text),
  body: Json
}

type Response = { status: Nat, body: Json }

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

-- The computing part: pure, total, and proved

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Option Weight := if h: 0 < grams ∧ grams ≤ 30000 then Some { grams, ok = h } else None

type Zone = | Mainland | Highlands | Offshore

def Zone.of (postcode: Text): Option Zone := match postcode with
  | "EH" ++ _ => Some Mainland
  | "IV" ++ _ => Some Highlands
  | "ZE" ++ _ => Some Offshore
  | _ => None

--| Pence for each started 100 g.
def Zone.rate: Zone → Nat
  | Mainland => 4
  | Highlands => 7
  | Offshore => 15

--| The price in pence: a fixed 250 and the zone's rate for each 100 g.
def Tariff.pence (zone: Zone) (weight: Weight): Nat := 250 + zone.rate * (weight.grams / 100)

--| No quote is over £47.50, whatever is asked for.
theorem Tariff.neverOver ∀ (zone: Zone) (weight: Weight): Tariff.pence zone weight ≤ 4750 :=
  let ok := weight.ok
  match zone with
    | Mainland => arithmetic
    | Highlands => arithmetic
    | Offshore => arithmetic

-- The service layer: knows nothing of HTTP

type UserId = new Text

type Role = | Customer | Staff

type Identity = { user: UserId, role: Role }

--| Who is calling. A function with `Caller` in its row can't be reached
--| without someone having signed in.
ability Caller where
  who: () → {Caller} Identity

type Level = | Debug | Info | Warn | Error

def Level.name: Level → Text
  | Debug => "debug"
  | Info => "info"
  | Warn => "warn"
  | Error => "error"

ability Log where
  write: (Level, Text, List (Text, Json)) → {Log} ()

def Log.info (message: Text) (fields: List (Text, Json)): {Log} () := Log.write (Info, message, fields)

type QuoteError =
  | WeightRefused (grams: Nat)
  | NoDelivery (postcode: Text)
  | TooHeavyOffshore (grams: Nat)

type Ask = { postcode: Text, grams: Nat }

type Quote = { pence: Nat, zone: Zone }

def QuoteService.quote (ask: Ask): {Caller, Log, Throw QuoteError} Quote :=
  let Some weight := Weight.parse ask.grams else throw (WeightRefused ask.grams)
  let Some zone := Zone.of ask.postcode else throw (NoDelivery ask.postcode)
  match zone with
    | Offshore => if weight.grams > 10000 then throw (TooHeavyOffshore weight.grams) else ()
    | _ => ()
  let pence := Tariff.pence zone weight
  Log.info "quoted" [("user", JText (Caller.who ()).user.value), ("pence", JNumber pence)]
  { pence, zone }

--| The rate for a zone, for staff. Sloppy on purpose: an unknown zone is a
--| plain `Fail`, which nobody mapped to an answer.
def QuoteService.rate (zone: Text): {Fail} Nat :=
  (Zone.of zone).orFail "no zone for '${zone}' in the rate table" |> .rate

-- The controller layer: routes, status codes, JSON

type ApiError = {
  status: Nat,
  code: Text,
  message: Text,
  details: List (Text, Json)
}

def ApiError.toResponse (error: ApiError): Response := {
  status = error.status,
  body = JObject [("code", JText error.code), ("message", JText error.message), ("details", JObject error.details)]
}

def QuoteError.toApi: QuoteError → ApiError
  | WeightRefused grams => {
    status = 422,
    code = "weight_refused",
    message = "a parcel weighs between 1 g and 30 kg",
    details = [("grams", JNumber grams)]
  }
  | NoDelivery postcode =>
    { status = 422, code = "no_delivery", message = "we don't deliver there", details = [("postcode", JText postcode)] }
  | TooHeavyOffshore grams => {
    status = 422,
    code = "too_heavy_offshore",
    message = "offshore parcels weigh at most 10 kg",
    details = [("grams", JNumber grams)]
  }

def notFound: ApiError := { status = 404, code = "no_such_route", message = "nothing here", details = [] }

def unauthorized: ApiError := { status = 401, code = "unauthorized", message = "who are you?", details = [] }

def forbidden: ApiError := { status = 403, code = "forbidden", message = "not for you", details = [] }

def badBody (why: Text): ApiError := { status = 400, code = "bad_body", message = why, details = [] }

--| Runs service code in a controller: its errors become the API's.
def calling (prog: () → {Throw QuoteError | e} a): {Throw ApiError | e} a :=
  handle prog() with
    | return result => result
    | Throw.raise error, _ => throw error.toApi

def Ask.fromJson (body: Json): {Fail} Ask :=
  { postcode = (body.field "postcode").asText, grams = (body.field "grams").asNat }

def staffOnly (): {Caller, Throw ApiError} () := match (Caller.who ()).role with
  | Staff => ()
  | Customer => throw forbidden

def QuoteController.quote (request: Request): {Caller, Log, Throw ApiError} Response :=
  let ask := Fail.recover (why => throw (badBody why)) (() => Ask.fromJson request.body)
  let quote := calling (() => QuoteService.quote ask)
  { status = 200, body = JObject [("pence", JNumber quote.pence)] }

def QuoteController.rate (zone: Text): {Caller, Fail, Throw ApiError} Response :=
  staffOnly ()
  { status = 200, body = JObject [("rate", JNumber (QuoteService.rate zone))] }

-- What wraps every request: each part a handler

--| A value that mustn't be printed: `"${secret}"` and a record holding one
--| show `***`.
type Secret = new Text

instance Secret.instShow: Show Secret := Show.fromText (_ => "***")

def differences: List Char → List Char → Nat
  | [], [] => 0
  | [a, ..as], [b, ..bs] => (if a == b then 0 else 1) + differences as bs
  | as, bs => as.length + bs.length

--| Whether `offered` is the secret, looking at every character whatever
--| the first difference is. A stand-in: the real one is a host operation.
def Secret.is (secret: Secret) (offered: Text): Bool := differences secret.value.chars offered.chars == 0

type Config = { logLevel: Level, proxySecret: Secret, waitMillis: Nat }

def Level.parse: Text → Option Level := match some
  | "debug" => Debug
  | "info" => Info
  | "warn" => Warn
  | "error" => Error

--| One setting, or the complaint about it.
def setting (environment: Map Text Text) (name: Text) (parse: Text → Option a): Result a Text :=
  match environment.get name with
    | None => Err "${name} is not set"
    | Some text =>
      match parse text with
        | Some value => Ok value
        | None => Err "${name} can't be '${text}'"

def complaint: Result a Text → List Text
  | Ok _ => []
  | Err why => [why]

--| The settings, read once; every mistake is reported, not only the first.
def Config.read (environment: Map Text Text): Result Config (List Text) :=
  let level := setting environment "LOG_LEVEL" Level.parse
  let secret := setting environment "PROXY_SECRET" (text => if text.length < 8 then None else Some (Secret text))
  let wait := setting environment "WAIT_MILLIS" Text.toNat
  match (level, secret, wait) with
    | (Ok logLevel, Ok proxySecret, Ok waitMillis) => Ok { logLevel, proxySecret, waitMillis }
    | _ => Err (complaint level ++ complaint secret ++ complaint wait)

--| Every line logged inside carries these fields too.
def withFields (extra: List (Text, Json)) (prog: () → {Log | e} a): {Log | e} a :=
  handle prog() with
    | return result => result
    | Log.write entry, resume =>
      let (level, message, fields) := entry
      Log.write (level, message, extra ++ fields)
      resume ()

--| Lines under `least` are dropped.
def fromLevel (least: Level) (prog: () → {Log | e} a): {Log | e} a :=
  handle prog() with
    | return result => result
    | Log.write entry, resume =>
      let (level, message, fields) := entry
      if level < least then resume ()
      else
        Log.write (level, message, fields)
        resume ()

--| One line for each request, with the status it was answered with.
def accessLog (request: Request) (prog: () → {Log | e} Response): {Log | e} Response :=
  let response := prog ()
  Log.info "request" [("path", JText (request.path |> Text.join '/')), ("status", JNumber response.status)]
  response

--| An error the code threw on purpose becomes its answer.
def errorsToAnswers (prog: () → {Throw ApiError | e} Response): {e} Response :=
  handle prog() with
    | return response => response
    | Throw.raise error, _ => error.toResponse

--| A failure nobody expected: the log gets the reason, the client doesn't.
def failuresToAnswers (prog: () → {Fail, Log | e} Response): {Log | e} Response :=
  Fail.recover
    (why =>
      Log.write (Error, "request failed", [("why", JText why)])
      { status = 500, body = JObject [("code", JText "internal"), ("message", JText "something went wrong")] })
    prog

--| Sign-in, first version: a proxy in front has checked the user's token and
--| says who it is in headers; the service checks the proxy's shared secret.
def signedIn (config: Config) (request: Request) (prog: () → {Caller, Log, Throw ApiError | e} a):
    {Log, Throw ApiError | e} a :=
  let Some offered := request.headers.lookup "x-proxy-secret"
    else
      Log.write (Warn, "sign-in refused", [("why", JText "no proxy secret")])
      throw unauthorized
  if config.proxySecret.is offered then
    let Some user := request.headers.lookup "x-user" else throw unauthorized
    let role := if request.headers.lookup "x-role" == Some "staff" then Staff else Customer
    handle prog() with
      | return result => result
      | Caller.who _, resume => resume { user = UserId user, role }
  else
    Log.write (Warn, "sign-in refused", [("why", JText "wrong proxy secret")])
    throw unauthorized

--| The routes. `health` is public: its arm has no `Caller`, and can't call
--| anything that needs one.
def routes (config: Config) (request: Request): {Log, Fail, Throw ApiError} Response :=
  match (request.method, request.path) with
    | (Get, ["health"]) => { status = 200, body = JObject [] }
    | (Post, ["quotes"]) => signedIn config request (() => QuoteController.quote request)
    | (Get, ["rates", zone]) => signedIn config request (() => QuoteController.rate zone)
    | _ => throw notFound

--| The whole wrapping, outermost first. The order is the design: see
--| request-pipeline.md §6.
def answer (config: Config) (id: Nat) (request: Request): {Log} Response := fromLevel config.logLevel (() =>
  withFields [("request_id", JNumber id)] (() =>
    accessLog request (() => failuresToAnswers (() => errorsToAnswers (() => routes config request)))))

-- Two wrong orders, each one line different from `answer`

--| Wrong: the access line is written inside the error mapping, so a request
--| that ends with a thrown error leaves no access line.
def answerAccessInside (config: Config) (id: Nat) (request: Request): {Log} Response := fromLevel config.logLevel (() =>
  withFields [("request_id", JNumber id)] (() =>
    failuresToAnswers (() => errorsToAnswers (() => accessLog request (() => routes config request)))))

--| Wrong: the request id goes on inside the sign-in, so the line about a
--| refused sign-in doesn't carry it.
def routesIdInside (config: Config) (id: Nat) (request: Request): {Log, Fail, Throw ApiError} Response :=
  match (request.method, request.path) with
    | (Post, ["quotes"]) =>
      signedIn config request (() => withFields [("request_id", JNumber id)] (() => QuoteController.quote request))
    | _ => throw notFound

def answerIdInside (config: Config) (id: Nat) (request: Request): {Log} Response := fromLevel config.logLevel (() =>
  accessLog request (() => failuresToAnswers (() => errorsToAnswers (() => routesIdInside config id request))))

-- Tests: the log is a list of JSON lines

def logToLines (prog: () → {Log, State (List Text) | e} a): {State (List Text) | e} a :=
  handle prog() with
    | return result => result
    | Log.write entry, resume =>
      let (level, message, fields) := entry
      let line := JObject ([("level", JText level.name), ("message", JText message)] ++ fields)
      State.modify (lines => lines ++ [line.render])
      resume ()

def config: Config := { logLevel = Info, proxySecret = Secret "correct horse", waitMillis = 2000 }

def quoteFor (secret postcode: Text) (grams: Nat): Request := {
  method = Post,
  path = ["quotes"],
  headers = [("x-proxy-secret", secret), ("x-user", "ada"), ("x-role", "customer")],
  body = JObject [("postcode", JText postcode), ("grams", JNumber grams)]
}

def rateFor (role zone: Text): Request := {
  method = Get,
  path = ["rates", zone],
  headers = [("x-proxy-secret", "correct horse"), ("x-user", "grace"), ("x-role", role)],
  body = JNull
}

def numbered: Nat → List Request → List (Nat, Request)
  | _, [] => []
  | n, [request, ..rest] => [(n, request), ..numbered (n + 1) rest]

--| Each status and body, and the log's lines, for requests numbered from 1
--| sent through `wrapping`.
def answersWith (wrapping: Config → Nat → Request → {Log} Response) (requests: List Request):
    (List (Nat, Text), List Text) :=
  let (lines, responses) := State.run [] (() =>
    (numbered 1 requests).map (numberedRequest =>
      logToLines (() => wrapping config numberedRequest.fst numberedRequest.snd)))
  (responses.map (response => (response.status, response.body.render)), lines)

def answers (requests: List Request): (List (Nat, Text), List Text) := answersWith answer requests

test "a quote" :=
  answers [quoteFor "correct horse" "EH1 1AA" 1200]
    == (
      [(200, "{\"pence\":298}")],
      ["{\"level\":\"info\",\"message\":\"quoted\",\"request_id\":1,\"user\":\"ada\",\"pence\":298}",
        "{\"level\":\"info\",\"message\":\"request\",\"request_id\":1,\"path\":\"quotes\",\"status\":200}"]
    )

test "each way of going wrong has its status" :=
  (answers [
        quoteFor "correct horse" "EH1 1AA" 5000000,
        quoteFor "correct horse" "ZE1 0AA" 12000,
        quoteFor "guess" "EH1 1AA" 1200,
        rateFor "customer" "EH",
        rateFor "staff" "EH",
        rateFor "staff" "XX",
        { method = Get, path = ["nowhere"], headers = [], body = JNull },
        { method = Get, path = ["health"], headers = [], body = JNull }
      ]).fst.map .fst
    == [422, 422, 401, 403, 200, 500, 404, 200]

test "an unexpected failure: the log gets the reason, the client doesn't" :=
  answers [rateFor "staff" "XX"]
    == (
      [(500, "{\"code\":\"internal\",\"message\":\"something went wrong\"}")],
      ["{\"level\":\"error\",\"message\":\"request failed\",\"request_id\":1,\"why\":\"no zone for 'XX' in the rate table\"}",
        "{\"level\":\"info\",\"message\":\"request\",\"request_id\":1,\"path\":\"rates/XX\",\"status\":500}"]
    )

def refusedThenBad: List Request := [quoteFor "guess" "EH1 1AA" 1200, quoteFor "correct horse" "EH1 1AA" 0]

test "every line carries its request's id, failed requests too" :=
  (answers refusedThenBad).snd
    == ["{\"level\":\"warn\",\"message\":\"sign-in refused\",\"request_id\":1,\"why\":\"wrong proxy secret\"}",
      "{\"level\":\"info\",\"message\":\"request\",\"request_id\":1,\"path\":\"quotes\",\"status\":401}",
      "{\"level\":\"info\",\"message\":\"request\",\"request_id\":2,\"path\":\"quotes\",\"status\":422}"]

test "wrong order 1: access log inside the error mapping loses failed requests' lines" :=
  (answersWith answerAccessInside refusedThenBad).snd
    == ["{\"level\":\"warn\",\"message\":\"sign-in refused\",\"request_id\":1,\"why\":\"wrong proxy secret\"}"]

test "wrong order 2: request id inside the sign-in leaves the refusal without one" :=
  (answersWith answerIdInside refusedThenBad).snd
    == ["{\"level\":\"warn\",\"message\":\"sign-in refused\",\"why\":\"wrong proxy secret\"}",
      "{\"level\":\"info\",\"message\":\"request\",\"path\":\"quotes\",\"status\":401}",
      "{\"level\":\"info\",\"message\":\"request\",\"path\":\"quotes\",\"status\":422}"]

test "a secret doesn't print, alone or inside a record" :=
  ("${config.proxySecret}", ("${[config.proxySecret]}".contains "horse")) == ("***", False)

test "every mistake in the settings is reported together" :=
  match Config.read (Map.fromList [("LOG_LEVEL", "loud"), ("PROXY_SECRET", "short")]) with
    | Ok _ => False
    | Err complaints =>
      complaints == ["LOG_LEVEL can't be 'loud'", "PROXY_SECRET can't be 'short'", "WAIT_MILLIS is not set"]

def main(): {IO} () :=
  let (responses, lines) := answers [quoteFor "correct horse" "EH1 1AA" 1200, rateFor "staff" "XX"]
  responses.map (response => IO.print "${response.fst} ${response.snd}")
  lines.map IO.print
  ()
