--| Meant to be refused: the likeliest mistakes with candidate A, for their
--| messages (docs/proposals/routing.md §4).
namespace Mistakes.Pipes

import Std (List, Nat, Option, Text)
import Routing.Base (Get, Handlers, ParcelId, Request, Response, Route, Routes)
import Routing.Pipes (Path, Paths)

def showByText (id: Text) (request: Request): Response := { status = 200, body = id }

-- 1. The handler takes text where the hole gives a `ParcelId`.
def wrongType: List (Route (Request → Response)) := [Routing.Pipes.Route.on Get Paths.parcel showByText]

-- 2. Two holes, and a handler that takes one.
def tooFew: List (Route (Request → Response)) := [Routing.Pipes.Route.on Get Paths.event Handlers.show]

-- 3. A route that wants a signed-in user, put in the public list.
def unguarded: List (Route (Request → Response)) := [Routing.Pipes.Route.on Get Paths.parcelsOf Handlers.parcelsOf]

-- 4. A link with a hole left empty.
def shortLink: Text := Paths.event.link (ParcelId 7)

-- 5. A route that an earlier one hides, in a list the compiler is asked about.
theorem hiddenIsReachable: Routes.unreachable Routing.Pipes.hidden = [] := byComputing
