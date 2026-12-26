-- Somebody else's untidy JSON through `@[json]` (SW-8593): what is read, and
-- what each wrong answer says. Run: stitchwort run docs/proposals/typed-http-client/untidy.sw
namespace Probe

import Std (Instant, IO, Json, List, Nat, Option, Result, Text)

@[json, json.tag "type"]
type Source =
  | @[json.name "card"] Card (last4: Text)
  | @[json.name "bank_account"] Bank (@[json.name "bank_name"] bankName: Text)

@[json]
type Charge = {
  id: Text,
  @[json.text] amount: Nat,
  @[json.name "created_at"] createdAt: Instant,
  source: Source
}

@[json]
type Charges = {
  data: List Charge,
  @[json.name "next_cursor"] nextCursor: Option Text
}

def show (text: Text): {IO} () := match (Json.decodeText text: Result Charges Json.Error) with
  | Ok page => IO.print "ok"
  | Err error => IO.print error.message

def main(): {IO} () :=
  show
      "{\"data\":[{\"id\":\"ch_1\",\"amount\":1250,\"created_at\":\"2026-12-24T14:08:01Z\",\"source\":{\"type\":\"card\",\"last4\":\"4242\"}}]}"
  show
      "{\"data\":[{\"id\":\"ch_1\",\"amount\":\"12\",\"created_at\":\"2026-12-24T14:08:01Z\",\"source\":{\"type\":\"wallet\",\"last4\":\"4242\"}}]}"
  show
      "{\"data\":[{\"id\":\"ch_1\",\"amount\":\"12.50\",\"created_at\":\"2026-12-24T14:08:01Z\",\"source\":{\"type\":\"card\",\"last4\":\"4242\"}}]}"
  show "{\"data\":{\"id\":7}}"
  show "<html>502 Bad Gateway</html>"
