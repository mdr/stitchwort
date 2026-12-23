--| Meant to be refused: the likeliest mistakes with candidate B.
namespace Mistakes.Records

import Std (List, Nat, Option, Text)
import Routing.Base (Get, Handlers, Hole, ParcelId, Request, Response, Route)
import Routing.Records (EventAt, ParcelAt, Path, Paths)

def showByText (id: Text) (request: Request): Response := { status = 200, body = id }

-- 1. The handler takes text where the hole gives a `ParcelId`.
def wrongType: List (Route (Request → Response)) := [Routing.Records.Route.on Get Paths.parcel (at => showByText at.id)]

-- 2. The handler asks for a hole this address doesn't have.
def noSuchHole: List (Route (Request → Response)) :=
  [Routing.Records.Route.on Get Paths.parcel (at => Handlers.event at.id at.seq)]

-- 3. A path that says where a link finds the wrong field.
def wrongField: Path EventAt EventAt :=
  Path.for ((id: ParcelId) (seq: Nat) => ({ id, seq }: EventAt))
    |> .at "parcels"
    |> .hole ParcelId.hole (.seq)
    |> .at "events"
    |> .hole (Hole.nat "seq") (.seq)

-- 4. A path with a hole missing: the record is never finished.
def holeMissing: Path EventAt EventAt :=
  Path.for ((id: ParcelId) (seq: Nat) => ({ id, seq }: EventAt)) |> .at "parcels" |> .hole ParcelId.hole (.id)

-- 5. A link with a hole left out.
def shortLink: Text := Paths.event.link { id = ParcelId 7 }
