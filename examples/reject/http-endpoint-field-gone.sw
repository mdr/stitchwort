-- expect-error: E-UNKNOWN-FIELD
-- A caller that reads a field the endpoint's answer no longer has.
import Std (Http, Result, SafeNat, Text)
import Std.Http (Client, Endpoint, Hole, Origin, Path, Problem)
import Std.Http.Method (Get)

@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Endpoint Text Zone := Endpoint.on Get (Path.from "zones" |> .hole (Hole.text "postcode")) Zone

def area (postcode: Text): {Client} Result SafeNat Problem :=
  match Addresses.zone.call (Origin.of "http://addresses:8080") postcode with
    | Ok found => Ok found.area
    | Err problem => Err problem
