namespace Common

import Std (Bytes, Int, Clock, Duration, Http, Instant, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Http (Client, Header, Headers, Link, Origin, Path, Problem, Request, Response, Status, Unanswered)
import Std.Http.Method (Get, Post)

--| An amount in a currency's smallest unit, as Stripe counts it: 1099 of `usd` is $10.99.
type Money = { minor: Nat, currency: Text }

--| `10.99 USD`; the currencies that have no smaller unit are written whole.
def Money.show (money: Money): Text :=
  let code := money.currency.toAsciiUpper
  if ["JPY", "KRW", "VND"].contains code then "${money.minor} ${code}"
  else "${money.minor / 100}.${"${money.minor % 100}".padLeft 2 '0'} ${code}"

test "money" := ({ minor = 1099, currency = "usd" }: Money).show == "10.99 USD"
test "money, few pence" := ({ minor = 1005, currency = "gbp" }: Money).show == "10.05 GBP"

--| The codec of a type whose JSON is one object that two types each read a part of, so the parts' keys lie side by side.
def alongside [auto first: Json.Codec a] [auto second: Json.Codec b] (parts: c → (a, b)) (make: a → b → c):
    Json.Codec c :=
  Json.Codec.via
    (whole =>
      let (one, two) := parts whole
      match (Json.encode one, Json.encode two) with
        | (Json.JObject xs, Json.JObject ys) => Json.JObject (xs ++ ys)
        | (other, _) => other)
    (json =>
      match (Json.decode json: Result a Json.Error) with
        | Err error => Err error.message
        | Ok one =>
          match (Json.decode json: Result b Json.Error) with
            | Err error => Err error.message
            | Ok two => Ok (make one two))

--| The codec of an option whose value's own codec reads free-form `Json`. Such a codec is handed the `null` itself, where
--| `Option` with any other codec would have read `None`.
def orNull [auto inner: Json.Codec a]: Json.Codec (Option a) :=
  Json.Codec.via
    (match
      | None => Json.JNull
      | Some value => Json.encode value)
    (match
      | Json.JNull => Ok None
      | json => (Json.decode json: Result a Json.Error).map Some |> .mapError (.message))

--| A body of form fields, which the client has no hole for.
def formRequest (fields: List (Text, Text)): Request := {
  method = Post,
  path = [],
  query = [],
  headers = Headers.empty.with (Header.of "content-type" "application/x-www-form-urlencoded"),
  body = (Text.joinWith (fields.map ((name, value) => "${Link.encode name}=${Link.encode value}")) "&").utf8
}

test "form fields" :=
  (formRequest [("metadata[case]", "a&b"), ("amount", "5")]).body.toText == Some "metadata%5Bcase%5D=a%26b&amount=5"

--| How long an API's refusal asks us to wait, where it is about a rate limit; `None` for any other answer.
type Limit = new (Response → Instant → Option Duration)

--| Most APIs: a 429, with `retry-after` or without.
def Limit.usual: Limit := Limit (response now =>
  if response.status.code == 429 then Some ((Refused response "").retryAfter now |> .getOr (Duration.ofSeconds 2))
  else None)

--| Sends the call, and after a rate limit waits and sends it again, at most `more` times. A rate-limited call was not
--| acted on, so this is right for one that creates something too. It doesn't wait for over `patience`.
def sendPolitely (limit: Limit) (patience: Duration) (more: Nat) (call: Http.Call):
    {Client, Clock} Result Response Unanswered :=
  let answer := Client.send call
  match more with
    | 0 => answer
    | Succ fewer =>
      let wait := answer.toOption.flatMap (response => limit.value response (Clock.now ()))
      match wait with
        | Some wait if wait ≤ patience =>
          Clock.pause wait
          sendPolitely limit patience fewer call
        | _ => answer

--| Runs `prog` with each of its calls sent politely, pages in the middle of a list among them.
def politely (limit: Limit) (prog: () → {Client, Clock | e} a): {Client, Clock | e} a :=
  handle prog() with
    | return result => result
    | send call, resume => resume (sendPolitely limit (Duration.ofSeconds 30) 3 call)
