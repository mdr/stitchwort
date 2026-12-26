-- Stripe's list of payment intents (the example of docs.stripe.com/api/payment_intents/object,
-- in the list wrapper of /api/pagination, cut to the fields read) through today's `@[json]` (SW-8610):
-- what the marks do, and what takes a codec by hand until the paper's
-- candidates are built. Run: stitchwort run docs/proposals/json-mapping/stripe.sw
namespace Probe

import Std (Instant, Int, IO, Json, List, Map, Option, Result, SafeInt, SafeNat, Spelling, Text)

-- WANTED (SW-8607): `@[json]` on the type, and each case's word from a
-- style, `@[json.names "snake_case"]`.
type Status =
  | RequiresPaymentMethod
  | RequiresConfirmation
  | RequiresAction
  | Processing
  | RequiresCapture
  | Canceled
  | Succeeded

def Status.spelling: Spelling Status :=
  Spelling.of (match
    | RequiresPaymentMethod => "requires_payment_method"
    | RequiresConfirmation => "requires_confirmation"
    | RequiresAction => "requires_action"
    | Processing => "processing"
    | RequiresCapture => "requires_capture"
    | Canceled => "canceled"
    | Succeeded => "succeeded")

instance Status.json: Json.Codec Status := Status.spelling.json

-- WANTED: `@[json.as Json.seconds] created: Instant` in place of this type.
type Created = { at: Instant }

instance Created.json: Json.Codec Created :=
  Json.Codec.via [inner := Json.intDigits] (created => created.at.toSeconds) (seconds =>
    Ok { at = Instant.ofSeconds seconds })

@[json]
type Intent = {
  id: Text,
  amount: SafeNat,
  currency: Text,
  created: Created,
  customer: Option Text,
  status: Status,
  metadata: Map Text Text,
  @[json.name "payment_method_types"] paymentMethodTypes: List Text
}

@[json]
type Intents = { data: List Intent, @[json.name "has_more"] hasMore: Bool }

def show (text: Text): {IO} () := match (Json.decodeText text: Result Intents Json.Error) with
  | Ok page => IO.print "ok: ${Json.encodeText page}"
  | Err error => IO.print error.message

def intent (status customer: Text): Text :=
  "{\"object\":\"list\",\"url\":\"/v1/payment_intents\",\"has_more\":false,\"data\":[{\"id\":\"pi_3MtwBwLkdIwHu7ix28a3tqPa\",\"object\":\"payment_intent\",\"amount\":2000,\"currency\":\"usd\",\"created\":1680800504,\"customer\":${customer},\"livemode\":false,\"metadata\":{\"order_id\":\"6735\"},\"payment_method_types\":[\"card\",\"link\"],\"status\":\"${status}\"}]}"

def main(): {IO} () :=
  show (intent "requires_payment_method" "null")
  show (intent "requires_review" "null")
  show (intent "succeeded" "{\"id\":\"cus_NffrFeUfNV2Hib\",\"object\":\"customer\"}")
