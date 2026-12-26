-- A type with no fields in any constructor is written as an object,
-- `{"tag":"paid"}`; most outside APIs write `"paid"`, which isn't read
-- (SW-8593). Run: stitchwort run docs/proposals/typed-http-client/enum.sw
namespace Probe

import Std (IO, Json, Result, Text)

@[json]
type Status = | @[json.name "paid"] Paid | @[json.name "open"] Open

@[json]
type Invoice = { id: Text, status: Status }

def show (text: Text): {IO} () := match (Json.decodeText text: Result Invoice Json.Error) with
  | Ok invoice => IO.print "ok: ${Json.encodeText invoice}"
  | Err error => IO.print error.message

def main(): {IO} () :=
  show "{\"id\":\"in_1\",\"status\":\"paid\"}"
  show "{\"id\":\"in_1\",\"status\":{\"tag\":\"paid\"}}"
