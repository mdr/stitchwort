-- Chapter 12: a path with several parameters holds a record.
import Std (Http, Nat, Option, Text)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)

-- begin asks
type ParcelsAsk = {
  zone: Nat,
  postcode: Option Text,
  limit: Option Nat,
  skip: Option Nat
}

def Paths.parcels: Path ParcelsAsk :=
  Path.of (zone postcode limit skip => { zone, postcode, limit, skip })
    |> .at "zones"
    |> .hole .zone (Hole.nat "id")
    |> .at "parcels"
    |> .query .postcode (Hole.text "postcode")
    |> .query .limit (Hole.nat "limit")
    |> .query .skip (Hole.nat "skip")
    |> .path

def routes: Http.Routes e :=
  [Route.on Get Paths.parcels (ask => Http.ok "zone ${ask.zone}, ${ask.limit.getOrElse 20} at most")]
-- end asks

-- begin asks-link
test "the next page" :=
  let ask: ParcelsAsk := { zone = 2, postcode = None, limit = Some 50, skip = None }
  Paths.parcels.link { ask | skip = Some 50 } == "/zones/2/parcels?limit=50&skip=50"
-- end asks-link
test "the handler takes the record" :=
  routes.answer (Http.Test.get "/zones/2/parcels?limit=5") == Http.ok "zone 2, 5 at most"
