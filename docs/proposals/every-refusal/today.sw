import Std (Fail, Http, IO, Json, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Http (ApiError, Path, Route, Status)
import Std.Http.Method (Post)

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Span = {
  start: SafeNat,
  finish: SafeNat,
  ordered: start.value < finish.value,
  sameDay: finish.value ≤ 1440
}

@[json]
type Booking = { ask: Ask, when: Span }

def routes: Http.Routes e := [Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok ask.postcode)]

def said (body: Text): Text := ((routes.answer (Http.Test.postText "/quotes" body)).body.toText).getOrElse "?"

def why (a: Type) [auto codec: Json.Codec a] (text: Text): Text := match Json.decodeText [a := a] text with
  | Ok _ => "ok"
  | Err error => error.message

def main(): {IO} () :=
  IO.print (said "{\"postcode\": 7, \"grams\": \"heavy\"}")
  IO.print (said "{\"grams\": 99999999999999999999}")
  IO.print (why Span "{\"start\": 1500, \"finish\": 1450}")
  IO.print (why Booking "{\"ask\": {\"postcode\": 7, \"grams\": 1}, \"when\": {\"start\": 1500, \"finish\": 1450}}")
  IO.print
    (why Booking
        "{\"ask\": {\"postcode\": \"EH1\", \"grams\": 99999999999999999999}, \"when\": {\"start\": 1500, \"finish\": 1450}}")
