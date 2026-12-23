--| Meant to be refused: the likeliest mistakes with candidate D.
namespace Mistakes.Addresses

import Std (List, Nat, Option, Text)
import Routing.Base (Get, Handlers, Method, ParcelId, Request, Response)
import Routing.Addresses (Spot)
import Routing.Records (Paths)

type Address = | Blank | Parcel (id: ParcelId) | Label (id: ParcelId)

-- 1. A new address, `Label`, with nothing said about what can be done there.
def Address.handlers: Address → List (Method, Request → Response)
  | Blank => [(Get, Handlers.blank)]
  | Parcel id => [(Get, Handlers.show id)]

-- 2. A table row that reads one address and prints another.
def crossed: Spot Address := Spot.of Paths.parcel (at => Parcel at.id) (match some | Blank => {})

-- 3. A link to an address with a hole left out.
def shortLink: Address := Parcel
