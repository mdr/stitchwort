-- `Std.Json` (std/Json): JSON text in, a computation, JSON text out, with the
-- conversions coming from each type's description.
--
-- `@[json]` on a type gives it its `Json.Codec`, written from the declaration
-- (docs/syntax.md, "Marks"). One type, `Booking`, has its instance written
-- by hand instead, as the mark writes it, for comparison. The types are those
-- of docs/proposals/microservices/layered.sw, with `SafeNat` where it has
-- `Nat` (a plain `Nat` has no JSON form unless the field says how it is
-- written: examples/accept/json-marks.sw), and a small quote service.

import Std (Described, Json, List, Option, Result, SafeNat, Text)
import Std.Described.Data (DCase)
import Std.Described.Shape (SRecord)
import Std.Json.Error (Mismatch)
import Std.Json.Step (AtIndex, AtKey)
import Std.Json.Whole (Whole)

-- A quote service: `{"postcode":"IV27 4AA","grams":1000}` in, `{"pence":1500}` out

@[json]
type QuoteRequest = { postcode: Text, grams: SafeNat }

@[json]
type Quote = { pence: SafeNat }

@[json]
type Refusal = { error: Text }

--| £5, and a penny a gram.
def QuoteRequest.price (request: QuoteRequest): Option Quote :=
  (SafeNat.ofNat (500 + request.grams.value)).map (pence => { pence })

--| The service: a request's body to the response's.
def quote (body: Text): Text := match (Json.decodeText body: Result QuoteRequest Json.Error) with
  | Err why => Json.encodeText ({ error = why.message }: Refusal)
  | Ok request =>
    match QuoteRequest.price request with
      | Some price => Json.encodeText price
      | None => Json.encodeText ({ error = "too heavy to price" }: Refusal)

test "a quote" := quote "{\"postcode\":\"IV27 4AA\",\"grams\":1000}" == "{\"pence\":1500}"

test "a quote, with spaces, another order and a key the service doesn't know" :=
  quote " { \"grams\" : 1000, \"signed\" : true, \"postcode\" : \"IV27 4AA\" } " == "{\"pence\":1500}"

test "a wrong field is named" :=
  quote "{\"postcode\":\"IV27 4AA\",\"grams\":\"ten\"}"
    == "{\"error\":\"grams: expected a whole number, found \\\"ten\\\"\"}"

test "a missing field is named" := quote "{\"postcode\":\"IV27 4AA\"}" == "{\"error\":\"missing field \\\"grams\\\"\"}"

test "a body that isn't JSON says where" :=
  quote "{\"postcode\":\"IV27 4AA\",\"grams\":}" == "{\"error\":\"line 1, column 32: expected a value, found '}'\"}"

test "a number a float can't hold is refused, not rounded" :=
  quote "{\"postcode\":\"IV27 4AA\",\"grams\":9007199254740993}"
    == "{\"error\":\"grams: expected a whole number from 0 to 9007199254740991, found 9007199254740993\"}"

test "the request's JSON form, pinned" := Json.outline QuoteRequest == "{postcode: Text, grams: SafeNat}"

-- The types of layered.sw that go into JSON

@[json]
type ParcelId = new SafeNat

-- By hand, as `@[json]` writes it.
type Booking = { postcode: Text, grams: SafeNat }

instance Booking.json: Json.Codec Booking := {
  described = {
    shape = SRecord "Booking" [
      { name = "postcode", shape = Json.shapeOf Text },
      { name = "grams", shape = Json.shapeOf SafeNat }
    ],
    toData = booking => DCase 0 [Json.dataOf booking.postcode, Json.dataOf booking.grams],
    fromData = match
      | DCase 0 [postcodeData, gramsData] =>
        let postcode <- Json.valueOf postcodeData
        let grams <- Json.valueOf gramsData
        Ok { postcode, grams }
      | _ => Described.notA "Booking"
  }
}

@[json]
type Booked = { id: ParcelId, pence: SafeNat }

@[json]
type ParcelView = {
  postcode: Text,
  grams: SafeNat,
  pence: SafeNat,
  note: Option Text
}

@[json]
type ParcelError =
  | WeightRefused (grams: SafeNat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)

@[json]
type ApiError = { status: SafeNat, code: Text, message: Text, details: Json }

--| A service error as the API's, its own JSON as the details: what stays by
--| hand is the status and code, which are decisions.
def ParcelError.toApi (error: ParcelError): ApiError := match error with
  | WeightRefused _ => {
    status = 422,
    code = "weight_refused",
    message = "a parcel weighs between 1 g and 30 kg",
    details = Json.encode error
  }
  | CourierRefused _ =>
    { status = 502, code = "courier_refused", message = "the courier won't take it", details = Json.encode error }
  | NoSuchParcel _ => { status = 404, code = "no_such_parcel", message = "no such parcel", details = Json.encode error }

def back [auto codec: Json.Codec a] (value: a): Result a Json.Error := Json.decodeText (Json.encodeText value)

test "a booking, read" :=
  Json.decodeText "{\"postcode\":\"EH1 1AA\",\"grams\":1200}" == Ok ({ postcode = "EH1 1AA", grams = 1200 }: Booking)

test "booked, written: a new type is its contents" :=
  Json.encodeText ({ id = ParcelId 41, pence = 1250 }: Booked) == "{\"id\":41,\"pence\":1250}"
    ∧ back ({ id = ParcelId 41, pence = 1250 }: Booked) == Ok { id = ParcelId 41, pence = 1250 }

test "a parcel's view, with and without its optional note" :=
  let plain: ParcelView := { postcode = "EH1 1AA", grams = 1200, pence = 1250, note = None }
  Json.encodeText plain == "{\"postcode\":\"EH1 1AA\",\"grams\":1200,\"pence\":1250}"
    ∧ back plain == Ok plain
    ∧ back { plain | note = Some "fragile" } == Ok { plain | note = Some "fragile" }

test "each error, out and back" :=
  [WeightRefused 50000, CourierRefused "strike", NoSuchParcel (ParcelId 7)].map Json.encodeText
    == ["{\"tag\":\"WeightRefused\",\"grams\":50000}", "{\"tag\":\"CourierRefused\",\"why\":\"strike\"}",
      "{\"tag\":\"NoSuchParcel\",\"id\":7}"]
    ∧ [WeightRefused 50000, CourierRefused "strike", NoSuchParcel (ParcelId 7)].map back
      == [Ok (WeightRefused 50000), Ok (CourierRefused "strike"), Ok (NoSuchParcel (ParcelId 7))]

test "an API error holds free-form details" :=
  Json.encodeText (NoSuchParcel (ParcelId 7)).toApi
    == "{\"status\":404,\"code\":\"no_such_parcel\",\"message\":\"no such parcel\",\"details\":{\"tag\":\"NoSuchParcel\",\"id\":7}}"
    ∧ back (CourierRefused "strike").toApi == Ok (CourierRefused "strike").toApi

test "a list of bookings, and the path to a wrong one" :=
  (Json.decodeText "[{\"postcode\":\"EH1 1AA\",\"grams\":1200},{\"postcode\":7,\"grams\":1}]": Result
    (List Booking)
    Json.Error)
    == Err (Mismatch [AtIndex 1, AtKey "postcode"] "expected text, found 7")

-- The same conversion written by hand, for comparison with `Booking.json`
-- above (the stop rule of deriving-from-shape.md §5.9: the instance must not
-- read worse than this).

def Booking.toJson (booking: Booking): Json :=
  JObject [("postcode", JText booking.postcode), ("grams", Json.nat booking.grams.value)]

def Booking.fromJson (json: Json): Result Booking Text :=
  let Some (JText postcode) := json.field "postcode" else Err "postcode: expected text"
  let Some (JNumber number) := json.field "grams" else Err "grams: expected a number"
  let Whole (OfNat value) := number.whole else Err "grams: expected a whole number"
  let Some grams := SafeNat.ofNat value else Err "grams: expected at most 9007199254740991"
  Ok { postcode, grams }

test "by hand and by description agree" :=
  let booking: Booking := { postcode = "EH1 1AA", grams = 1200 }
  booking.toJson == Json.encode booking ∧ Booking.fromJson booking.toJson == Ok booking
