-- expect-error: E-AUTO-FALSE
-- An endpoint on a path with `.request`: the handler would see headers that
-- nothing tells a caller to send. The message says so.
import Std (Http, SafeNat, Text)
import Std.Http (Endpoint, Hole, Path, Request)
import Std.Http.Method (Get)

@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Endpoint (Text, Request) Zone :=
  Endpoint.on Get (Path.from "zones" |> .hole (Hole.text "postcode") |> .request) Zone
