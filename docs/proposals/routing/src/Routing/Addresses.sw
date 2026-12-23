--| Candidate D, "an address type": every address the service has is a
--| constructor of one type, as in Yesod, PureScript's routing-duplex and
--| OCaml's ppx_deriving_router. A table says how each is written; the
--| handlers are one `match` over the type, which the compiler checks is
--| complete, and a link is `Address.link (Parcel id)`. Those libraries
--| generate the table from the type; here it is written by hand, over
--| candidate B's paths.
namespace Routing.Addresses

import Std (List, Nat, Option, Text)
import Routing.Base (
  Booked,
  Booking,
  Delete,
  Fit,
  Fits,
  Get,
  Handlers,
  Method,
  NoFit,
  ParcelId,
  Post,
  Refused,
  Request,
  Response,
  Segment,
  Shape,
  Status,
  UserId,
  request,
  signedIn
)
import Routing.Records (Path, Paths)

type Address =
  | Quotes
  | Parcels (status: Option Status)
  | Blank
  | Parcel (id: ParcelId)
  | Event (id: ParcelId) (seq: Nat)
  | ParcelsOf (user: UserId)
  | Refund (id: ParcelId)

--| How one kind of address is written: read from a request, and printed
--| when the address is of this kind.
type Spot (a: Type) = {
  shape: List Segment,
  read: Request → Fit a,
  print: a → Option Text
}

def Spot.of (path: Path r r) (into: r → a) (from: a → Option r): Spot a := {
  shape = path.shape,
  read = request => (path.read request).map into,
  print = address => (from address).map path.link
}

def Spot.under (spot: Spot a) (prefix: Text): Spot a := {
  shape = [Segment.Fixed prefix, ..spot.shape],
  read = request =>
    match request.path with
      | [first, ..rest] => if first == prefix then spot.read { request | path = rest } else NoFit
      | [] => NoFit,
  print = address => (spot.print address).map (text => "/${prefix}${text}")
}

def Address.table: List (Spot Address) := [
  Spot.of Paths.quotes (_ => Quotes) (match some | Quotes => {}),
  Spot.of Paths.search (at => Parcels at.status) (match some | Parcels status => { status }),
  Spot.of Paths.blank (_ => Blank) (match some | Blank => {}),
  Spot.of Paths.parcel (at => Parcel at.id) (match some | Parcel id => { id }),
  Spot.of Paths.event (at => Event at.id at.seq) (match some | Event id seq => { id, seq }),
  Spot.of Paths.parcelsOf (at => ParcelsOf at.user) (match some | ParcelsOf user => { user }) |> .under "admin",
  Spot.of Paths.refund (at => Refund at.id) (match some | Refund id => { id }) |> .under "admin"
]

def Address.read (request: Request): Fit Address :=
  (Address.table.map (spot => spot.read request)).find (fit => ¬fit.missed) |> .getOr NoFit

def Address.link (address: Address): Text := Address.table.filterMap (spot => spot.print address) |> .head |> .getOr "/"

def taking (read: Text → Option a) (kind: Text) (handler: a → Request → Response) (request: Request): Response :=
  match read request.body with
    | Some value => handler value request
    | None => { status = 400, body = "the body is not a ${kind}" }

def behindSignIn (handler: UserId → Request → Response) (request: Request): Response := match signedIn request with
  | Some user => handler user request
  | None => { status = 401, body = "who are you?" }

--| What can be done at each address. No arm for a new constructor is a
--| compile error, and the methods listed are the 405's `Allow`.
def Address.handlers: Address → List (Method, Request → Response)
  | Quotes => [(Post, taking Booking.read "Booking" Handlers.quote)]
  | Parcels status => [(Get, Handlers.list status), (Post, taking Booking.read "Booking" Handlers.book)]
  | Blank => [(Get, Handlers.blank)]
  | Parcel id => [(Get, Handlers.show id), (Delete, Handlers.cancel id)]
  | Event id seq => [(Get, Handlers.event id seq)]
  | ParcelsOf user => [(Get, behindSignIn (admin => Handlers.parcelsOf admin user))]
  | Refund id => [(Post, behindSignIn (admin => Handlers.refund admin id))]

def respond (request: Request): Response := match Address.read request with
  | NoFit => { status = 404, body = "nothing here" }
  | Refused why => { status = 400, body = why }
  | Fits address =>
    match address.handlers.find (.fst.same request.method) with
      | Some (_, handler) => handler request
      | None => { status = 405, body = "allow: ${address.handlers.map (.fst.name) |> Text.join ','}" }

def answer (request: Request): (Nat, Text) := (let response := respond request; (response.status, response.body))

test "answers" :=
  [
    answer { request Post ["parcels"] | body = "EH1 1AA,1200" },
    answer { request Post ["parcels"] | body = "a heavy one" },
    answer { request Get ["parcels"] | query = [("status", "booked")] },
    answer { request Get ["parcels"] | query = [("status", "lost")] },
    answer (request Get ["parcels", "new"]),
    answer (request Get ["parcels", "7"]),
    answer (request Get ["parcels", "7", "events", "2"]),
    answer (request Get ["parcels", "seven"]),
    answer (request Post ["parcels", "7"]),
    answer (request Get ["admin", "users", "grace", "parcels"]),
    answer (request Get ["admin", "users", "grace", "parcels"]).signed
  ]
    == [
      (201, "booked to EH1 1AA"),
      (400, "the body is not a Booking"),
      (200, "list booked"),
      (400, "status is not a Status"),
      (200, "a blank form"),
      (200, "parcel 7"),
      (200, "parcel 7 event 2"),
      (404, "nothing here"),
      (405, "allow: GET,DELETE"),
      (401, "who are you?"),
      (200, "ada reads grace's parcels")
    ]

test "links are printed from addresses" :=
  [(Event (ParcelId 7) 2).link, (Parcels (Some Booked)).link, Blank.link, (Refund (ParcelId 7)).link]
    == ["/parcels/7/events/2", "/parcels?status=booked", "/parcels/new", "/admin/parcels/7/refund"]

test "the paths, listed" :=
  Address.table.map (spot => "/" ++ (spot.shape.map Segment.shown |> Text.join '/'))
    == ["/quotes", "/parcels", "/parcels/new", "/parcels/{id: ParcelId}", "/parcels/{id: ParcelId}/events/{seq: Nat}",
      "/admin/users/{user: UserId}/parcels", "/admin/parcels/{id: ParcelId}/refund"]
