-- expect-error: E-TYPE-MISMATCH
-- A handler that answers another type than its endpoint says: the callers
-- would read the answer as a `Zone`.
import Std (Http, SafeNat, Text)
import Std.Http (Endpoint, Hole, Path, Route)
import Std.Http.Method (Get)

@[json]
type Zone = { zone: SafeNat }

def Addresses.zone: Endpoint Text Zone := Endpoint.on Get (Path.from "zones" |> .hole (Hole.text "postcode")) Zone

def routes: Http.Routes e := [Route.serving Addresses.zone (postcode => "zone 4")]
