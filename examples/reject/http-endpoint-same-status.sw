-- expect-error: E-AUTO-FALSE
-- Two refusals with one status: a caller couldn't tell which type to read.
import Std (Http, Result, SafeNat, Text)
import Std.Http (Endpoint, Hole, Path, Status)
import Std.Http.Method (Get)

@[json]
type Zone = { zone: SafeNat }

@[json]
type NoZone = { postcode: Text }

@[json]
type Moved = { to: Text }

def Addresses.zone: Endpoint Text (Result (Result Zone NoZone) Moved) :=
  Endpoint.on Get (Path.from "zones" |> .hole (Hole.text "postcode")) Zone
    |> .refusing Status.notFound NoZone
    |> .refusing Status.notFound Moved
