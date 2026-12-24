-- An order placed at a moment, to arrive by a day, answered as JSON
-- (std/Instant, std/Date). In JSON both are their standard text, with no
-- mark on the field, and in the service's OpenAPI document they are strings
-- whose format is `date-time` and `date`.
import Std (Clock, Date, Fail, Http, Instant, IO, Json, SafeNat, Text, Throw)
import Std.Http (ApiError, Path, Request, Response, Route)
import Std.Http.Method (Post)

@[json]
type NewOrder = { item: Text, quantity: SafeNat, arriveBy: Option Date }

@[json]
type Order = { item: Text, quantity: SafeNat, placed: Instant, arriveBy: Date }

--| The order as it is taken now: it arrives a week later unless the
--| customer named a day.
def NewOrder.place (new: NewOrder): {Clock} Order :=
  let placed := Clock.now ()
  { item = new.item, quantity = new.quantity, placed, arriveBy = new.arriveBy.getOr (placed.date.addDays 7) }

def order (new: NewOrder): {Clock, Throw ApiError} Response :=
  let taken := new.place
  if taken.arriveBy < taken.placed.date then
    Http.refuse Http.Status.unprocessable "too_early" "the order would arrive before it was placed"
  else Http.created taken

def respond (request: Request): {Clock, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.on Post (Path.from "orders" |> .body NewOrder) order] request

--| Eight minutes past two on Christmas Eve, in UTC.
def christmasEve: Instant := Instant.at (Date.of 2026 12 24) 14 8 1

--| What the service answers this body then: the status and the text.
def answerTo (body: Text): (Nat, Text) := Clock.fixed christmasEve (() =>
  let response := Http.answer respond (Http.Test.postText "/orders" body)
  (response.status.code, response.body.toText.getOrElse ""))

test "an order says when it was placed, and arrives a week later" :=
  answerTo "{\"item\":\"kettle\",\"quantity\":1}"
    == (201, "{\"item\":\"kettle\",\"quantity\":1,\"placed\":\"2026-12-24T14:08:01Z\",\"arriveBy\":\"2026-12-31\"}")

test "a day that doesn't exist is refused, saying which field and what was expected" :=
  answerTo "{\"item\":\"kettle\",\"quantity\":1,\"arriveBy\":\"2027-02-30\"}"
    == (
      400,
      "{\"code\":\"bad_body\",\"message\":\"arriveBy: expected a day such as \\\"2026-12-24\\\", found \\\"2027-02-30\\\"\"}"
    )

test "a day already past is refused" :=
  (answerTo "{\"item\":\"kettle\",\"quantity\":1,\"arriveBy\":\"2026-12-23\"}").fst == 422

test "the order is read back, and from a clock in Paris too" :=
  let from := (placed: Text) =>
    (Json.decodeText "{\"item\":\"kettle\",\"quantity\":1,\"placed\":\"${placed}\",\"arriveBy\":\"2026-12-31\"}": Result
        Order Json.Error).map
      (.placed)
  [from "2026-12-24T14:08:01Z", from "2026-12-24T15:08:01+01:00"] == [Ok christmasEve, Ok christmasEve]

-- True of every moment a client can be sent, not only the ones a test tries.
theorem placedReadBack ∀ (placed: Instant)
    (inRange: 1 ≤ placed.date.year ∧ placed.date.year ≤ 9999):
    Json.decode (Json.encode placed) = Ok placed :=
  Json.decodeEncodeInstant placed inRange

def main(): {IO} () := Clock.fixed christmasEve (() =>
  IO.print (Json.encodeText ({ item = "kettle", quantity = 1, arriveBy = None }: NewOrder).place))
