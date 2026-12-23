--| Meant to be refused: the likeliest mistakes with candidate C.
namespace Mistakes.Patterns

import Std (List, Nat, Option, Text)
import Routing.Base (Get, Handlers, ParcelId, Request, Response, Route)
import Routing.Patterns (Link, Pattern)

-- 1. The hole has no kind, so it is text, and the handler wants a number.
def wrongType: List (Route (Request → Response)) :=
  [Routing.Patterns.Route.on Get "/parcels/{id}" (id => Handlers.show (ParcelId id))]

-- 2. Two holes, and a handler that takes one.
def tooFew: List (Route (Request → Response)) :=
  [Routing.Patterns.Route.on Get "/parcels/{id:Nat}/events/{seq:Nat}" (id => Handlers.show (ParcelId id))]

-- 3. A kind that doesn't exist (`nat` for `Nat`).
def badKind: List (Route (Request → Response)) :=
  [Routing.Patterns.Route.on Get "/parcels/{id:nat}" (id => Handlers.show (ParcelId id))]

-- 4. A brace left open.
def openBrace: List (Route (Request → Response)) := [Routing.Patterns.Route.on Get "/parcels/{id" Handlers.blank]

-- 5. A link with a hole left empty.
def shortLink: Text := Link.to "/parcels/{id:Nat}/events/{seq:Nat}" 7
