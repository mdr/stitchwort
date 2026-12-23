--| What every candidate in docs/proposals/routing.md shares: a request, the
--| parcel service's handlers as plain typed functions, a route as a value, and
--| what a list of routes can be asked (find, list, which routes can never be
--| reached). The candidates differ only in how a `Route` is written.
namespace Routing.Base

import Std (List, Nat, Option, Text)

type Method = | Get | Post | Delete

def Method.name: Method → Text
  | Get => "GET"
  | Post => "POST"
  | Delete => "DELETE"

def Method.same (a b: Method): Bool := a.name == b.name

type Request = {
  method: Method,
  path: List Text,
  query: List (Text, Text),
  headers: List (Text, Text),
  body: Text
}

type Response = { status: Nat, body: Text }

-- The domain

type ParcelId = new Nat

type UserId = new Text

type Status = | Booked | Delivered

def Status.name: Status → Text
  | Booked => "booked"
  | Delivered => "delivered"

def Status.read: Text → Option Status := match some
  | "booked" => Booked
  | "delivered" => Delivered

type Booking = { postcode: Text, grams: Nat }

--| Stands in for JSON: `EH1 1AA,1200`.
def Booking.read (body: Text): Option Booking := match (body.split ',').toList with
  | [postcode, weight] => weight.toNat.map (grams => { postcode, grams })
  | _ => None

-- The handlers, which know nothing of paths: each takes typed values.

def Handlers.quote (booking: Booking) (request: Request): Response := { status = 200, body = "quote ${booking.grams}" }

def Handlers.book (booking: Booking) (request: Request): Response :=
  { status = 201, body = "booked to ${booking.postcode}" }

def Handlers.list (status: Option Status) (request: Request): Response :=
  { status = 200, body = "list ${(status.map Status.name).getOr "all"}" }

def Handlers.blank (request: Request): Response := { status = 200, body = "a blank form" }

def Handlers.show (id: ParcelId) (request: Request): Response := { status = 200, body = "parcel ${id.value}" }

def Handlers.event (id: ParcelId) (seq: Nat) (request: Request): Response :=
  { status = 200, body = "parcel ${id.value} event ${seq}" }

def Handlers.cancel (id: ParcelId) (request: Request): Response := { status = 204, body = "" }

def Handlers.parcelsOf (admin user: UserId) (request: Request): Response :=
  { status = 200, body = "${admin.value} reads ${user.value}'s parcels" }

def Handlers.refund (admin: UserId) (id: ParcelId) (request: Request): Response :=
  { status = 200, body = "${admin.value} refunds ${id.value}" }

def signedIn (request: Request): Option UserId := match request.headers.lookup "authorization" with
  | Some "Bearer s3cret" => Some (UserId "ada")
  | _ => None

-- Holes

--| How one piece of an address (a path segment, a query value) is read as an
--| `a` and printed back, and what a listing calls it.
type Hole (a: Type) = {
  name: Text,
  kind: Text,
  read: Text → Option a,
  show: a → Text
}

def Hole.nat (name: Text): Hole Nat := { name, kind = "Nat", read = .toNat, show = n => "${n}" }

def Hole.text (name: Text): Hole Text := { name, kind = "Text", read = text => Some text, show = text => text }

def ParcelId.hole: Hole ParcelId :=
  { name = "id", kind = "ParcelId", read = text => text.toNat.map ParcelId, show = id => "${id.value}" }

def UserId.hole: Hole UserId := { name = "user", kind = "UserId", read = text => Some (UserId text), show = .value }

def Status.hole: Hole Status := { name = "status", kind = "Status", read = Status.read, show = Status.name }

-- A route as a value

--| One piece of a route's path, as data. A `Typed` piece keeps its reader's
--| verdict on a text, so that routes can be compared without running handlers.
type Segment =
  | Fixed (text: Text)
  | Typed (name: Text) (kind: Text) (takes: Text → Bool)

def Segment.of (hole: Hole a): Segment := Typed hole.name hole.kind (text => (hole.read text).isSome)

def Segment.shown: Segment → Text
  | Fixed text => text
  | Typed name kind _ => "{${name}: ${kind}}"

--| What a route makes of a request: it fits, the address is its own but the
--| request is wrong (a 400, with why), or the address is not this route's.
type Fit (h: Type) = | Fits (found: h) | Refused (why: Text) | NoFit

def Fit.map (fit: Fit a) (f: a → b): Fit b := match fit with
  | Fits found => Fits (f found)
  | Refused why => Refused why
  | NoFit => NoFit

type Route (h: Type) = {
  method: Method,
  shape: List Segment,
  -- what else it reads, for a listing: `?status: Status`, `body: Booking`
  extras: List Text,
  run: Request → Fit h
}

def Route.map (route: Route a) (f: a → b): Route b :=
  { method = route.method, shape = route.shape, extras = route.extras, run = request => (route.run request).map f }

type Found (h: Type) =
  | Handler (handler: h)
  | BadRequest (why: Text)
  | WrongMethod (allowed: List Method)
  | NoSuchPath

def Fit.missed: Fit h → Bool := matches | NoFit

--| The first route that fits the method and path. When only the path fits,
--| the methods that would have: a 405 must list them (RFC 9110 §15.5.6).
def Routes.find (routes: List (Route h)) (request: Request): Found h :=
  let onPath := routes.filterMap (route =>
    let fit := route.run request
    if fit.missed then None else Some (route.method, fit))
  match onPath.find (candidate => candidate.fst.same request.method) with
    | Some (_, Fits handler) => Handler handler
    | Some (_, Refused why) => BadRequest why
    | _ => if onPath.isEmpty then NoSuchPath else WrongMethod (onPath.map (.fst))

def Routes.respond (routes: List (Route (Request → Response))) (request: Request): Response :=
  match Routes.find routes request with
    | Handler handler => handler request
    | BadRequest why => { status = 400, body = why }
    | WrongMethod allowed => { status = 405, body = "allow: ${allowed.map Method.name |> Text.join ','}" }
    | NoSuchPath => { status = 404, body = "nothing here" }

def Route.line (route: Route h): Text :=
  let path := "${route.method.name} /" ++ (route.shape.map Segment.shown |> Text.join '/')
  if route.extras.isEmpty then path else path ++ " " ++ (route.extras |> Text.join ' ')

--| The routes as lines, `GET /parcels/{id: ParcelId}`: what a listing or an
--| OpenAPI description is printed from.
def Routes.describe (routes: List (Route h)): List Text := routes.map Route.line

-- Nesting

--| The routes under a fixed first segment: `Routes.under "admin" routes`.
def Routes.under (prefix: Text) (routes: List (Route h)): List (Route h) := routes.map (route =>
  {
    method = route.method,
    shape = [Fixed prefix, ..route.shape],
    extras = route.extras,
    run = request =>
      match request.path with
        | [first, ..rest] => if first == prefix then route.run { request | path = rest } else NoFit
        | [] => NoFit
  })

--| Routes whose handlers want a signed-in user, as routes that answer 401
--| without one.
def Routes.behindSignIn (routes: List (Route (UserId → Request → Response))): List (Route (Request → Response)) :=
  routes.map (route =>
    { route.map (handler =>
      request =>
        match signedIn request with
          | Some user => handler user request
          | None => { status = 401, body = "who are you?" }) |
      extras = route.extras ++ ["signed in"]
    })

-- Overlap

--| Whether every path the second shape takes, the first takes too, judged
--| from the shapes alone: a hole covers a fixed segment it would read, and a
--| hole of the same kind.
def Segment.covers: Segment → Segment → Bool
  | Fixed a, Fixed b => a == b
  | Fixed _, Typed _ _ _ => False
  | Typed _ _ takes, Fixed b => takes b
  | Typed _ kind _, Typed _ other _ => kind == "Text" ∨ kind == other

def Shape.covers: List Segment → List Segment → Bool
  | [], [] => True
  | [a, ..as], [b, ..bs] => a.covers b ∧ Shape.covers as bs
  | _, _ => False

--| The routes that can never answer, each with the earlier route that takes
--| every request it would.
def Routes.unreachable: List (Route h) → List (Text, Text)
  | [] => []
  | [first, ..rest] =>
    (rest.filter (later => later.method.same first.method ∧ Shape.covers first.shape later.shape)
      |> .map (later => (later.line, first.line)))
      ++ Routes.unreachable rest

-- Requests for the tests

def request (method: Method) (path: List Text): Request := { method, path, query = [], headers = [], body = "" }

def Request.signed (request: Request): Request := { request | headers = [("authorization", "Bearer s3cret")] }

def answer (routes: List (Route (Request → Response))) (request: Request): (Nat, Text) :=
  let response := Routes.respond routes request
  (response.status, response.body)
