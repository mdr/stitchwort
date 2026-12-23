--| Candidate B, "records": an address is a record with a field for each
--| hole, and a path says how to read one from a request and print one back.
--| Handlers and links name the holes: `at.id`, `{ id = ParcelId 7, seq = 2 }`.
namespace Routing.Records

import Std (List, Nat, Option, Text)
import Routing.Base (
  Booked,
  Booking,
  Delete,
  Fit,
  Fits,
  Fixed,
  Get,
  Handlers,
  Hole,
  Method,
  NoFit,
  ParcelId,
  Post,
  Refused,
  Request,
  Response,
  Route,
  Routes,
  Segment,
  Status,
  UserId,
  answer,
  request
)

type Link = { segments: List Text, query: List (Text, Text) }

def Link.text (link: Link): Text :=
  let path := "/" ++ (link.segments |> Text.join '/')
  if link.query.isEmpty then path
  else path ++ "?" ++ (link.query.map (pair => pair.fst ++ "=" ++ pair.snd) |> Text.join '&')

def Link.asking (link: Link) (name: Text): Option Text → Link
  | Some value => { link | query = link.query ++ [(name, value)] }
  | None => link

--| A path for the address type `r`, part built: `k` is what the function
--| that makes an `r` still wants. A finished path is a `Path r r`.
type Path (r: Type) (k: Type) = {
  shape: List Segment,
  extras: List Text,
  feed: Request → List Text → Fit (k, List Text),
  print: r → Link → Link
}

--| Starts a path for `r` from the function that makes one of its holes'
--| values, in the order the holes come.
def Path.for (make: k): Path r k :=
  { shape = [], extras = [], feed = _ segments => Fits (make, segments), print = _ link => link }

def Path.at (path: Path r k) (name: Text): Path r k := {
  shape = path.shape ++ [Fixed name],
  extras = path.extras,
  feed = asked segments =>
    match path.feed asked segments with
      | Fits (make, [segment, ..rest]) => if segment == name then Fits (make, rest) else NoFit
      | Fits _ => NoFit
      | Refused why => Refused why
      | NoFit => NoFit,
  print = address link => (let before := path.print address link; { before | segments = before.segments ++ [name] })
}

--| A segment read as an `a`; `field` is where a link finds its value.
def Path.hole (path: Path r (a → k)) (hole: Hole a) (field: r → a): Path r k := {
  shape = path.shape ++ [Segment.of hole],
  extras = path.extras,
  feed = asked segments =>
    match path.feed asked segments with
      | Fits (make, [segment, ..rest]) =>
        match hole.read segment with
          | Some value => Fits (make value, rest)
          | None => NoFit
      | Fits _ => NoFit
      | Refused why => Refused why
      | NoFit => NoFit,
  print = address link =>
    (let before := path.print address link; { before | segments = before.segments ++ [hole.show (field address)] })
}

--| A query parameter that may be absent, after the path's last segment.
def Path.query (path: Path r (Option a → k)) (hole: Hole a) (field: r → Option a): Path r k := {
  shape = path.shape,
  extras = path.extras ++ ["?${hole.name}: ${hole.kind}"],
  feed = asked segments =>
    match path.feed asked segments with
      | Fits (_, [_, .._]) => NoFit
      | Fits (make, rest) =>
        match asked.query.lookup hole.name with
          | None => Fits (make None, rest)
          | Some text =>
            match hole.read text with
              | Some value => Fits (make (Some value), rest)
              | None => Refused "${hole.name} is not a ${hole.kind}"
      | Refused why => Refused why
      | NoFit => NoFit,
  print = address link => Link.asking (path.print address link) hole.name ((field address).map hole.show)
}

def Path.read (path: Path r r) (request: Request): Fit r := match path.feed request request.path with
  | Fits (address, []) => Fits address
  | Fits _ => NoFit
  | Refused why => Refused why
  | NoFit => NoFit

def Path.link (path: Path r r) (address: r): Text := (path.print address { segments = [], query = [] }).text

def Route.on (method: Method) (path: Path r r) (handler: r → h): Route h :=
  { method, shape = path.shape, extras = path.extras, run = request => (path.read request).map handler }

--| A route whose handler also takes the body, read as a `b`.
def Route.taking (kind: Text) (read: Text → Option b) (method: Method) (path: Path r r) (handler: r → b → h): Route h :=
  {
    method,
    shape = path.shape,
    extras = path.extras ++ ["body: ${kind}"],
    run = request =>
      match path.read request with
        | Fits address =>
          match read request.body with
            | Some body => Fits (handler address body)
            | None => Refused "the body is not a ${kind}"
        | Refused why => Refused why
        | NoFit => NoFit
  }

-- The parcel service's addresses: a type for each shape of address, and a
-- path for each address.

type Nowhere = {}

type ParcelAt = { id: ParcelId }

type EventAt = { id: ParcelId, seq: Nat }

type Search = { status: Option Status }

type UserAt = { user: UserId }

def Paths.quotes: Path Nowhere Nowhere := Path.for ({}: Nowhere) |> .at "quotes"

def Paths.parcels: Path Nowhere Nowhere := Path.for ({}: Nowhere) |> .at "parcels"

def Paths.search: Path Search Search :=
  Path.for ((status: Option Status) => ({ status }: Search)) |> .at "parcels" |> .query Status.hole (.status)

def Paths.blank: Path Nowhere Nowhere := Paths.parcels |> .at "new"

def Paths.parcel: Path ParcelAt ParcelAt :=
  Path.for ((id: ParcelId) => ({ id }: ParcelAt)) |> .at "parcels" |> .hole ParcelId.hole (.id)

def Paths.event: Path EventAt EventAt :=
  Path.for ((id: ParcelId) (seq: Nat) => ({ id, seq }: EventAt))
    |> .at "parcels"
    |> .hole ParcelId.hole (.id)
    |> .at "events"
    |> .hole (Hole.nat "seq") (.seq)

def Paths.parcelsOf: Path UserAt UserAt :=
  Path.for ((user: UserId) => ({ user }: UserAt)) |> .at "users" |> .hole UserId.hole (.user) |> .at "parcels"

def Paths.refund: Path ParcelAt ParcelAt :=
  Path.for ((id: ParcelId) => ({ id }: ParcelAt)) |> .at "parcels" |> .hole ParcelId.hole (.id) |> .at "refund"

def admin: List (Route (UserId → Request → Response)) := [
  Route.on Get Paths.parcelsOf (at admin => Handlers.parcelsOf admin at.user),
  Route.on Post Paths.refund (at admin => Handlers.refund admin at.id)
]

def routes: List (Route (Request → Response)) := [
  Route.taking "Booking" Booking.read Post Paths.quotes (_ booking => Handlers.quote booking),
  Route.taking "Booking" Booking.read Post Paths.parcels (_ booking => Handlers.book booking),
  Route.on Get Paths.search (at => Handlers.list at.status),
  Route.on Get Paths.blank (_ => Handlers.blank),
  Route.on Get Paths.parcel (at => Handlers.show at.id),
  Route.on Get Paths.event (at => Handlers.event at.id at.seq),
  Route.on Delete Paths.parcel (at => Handlers.cancel at.id),
  ..Routes.under "admin" (Routes.behindSignIn admin)
]

test "the routes, listed" :=
  Routes.describe routes
    == ["POST /quotes body: Booking", "POST /parcels body: Booking", "GET /parcels ?status: Status", "GET /parcels/new",
      "GET /parcels/{id: ParcelId}", "GET /parcels/{id: ParcelId}/events/{seq: Nat}", "DELETE /parcels/{id: ParcelId}",
      "GET /admin/users/{user: UserId}/parcels signed in", "POST /admin/parcels/{id: ParcelId}/refund signed in"]

test "answers" :=
  [
    answer routes { request Post ["parcels"] | body = "EH1 1AA,1200" },
    answer routes { request Post ["parcels"] | body = "a heavy one" },
    answer routes { request Get ["parcels"] | query = [("status", "booked")] },
    answer routes { request Get ["parcels"] | query = [("status", "lost")] },
    answer routes (request Get ["parcels", "new"]),
    answer routes (request Get ["parcels", "7"]),
    answer routes (request Get ["parcels", "7", "events", "2"]),
    answer routes (request Get ["parcels", "seven"]),
    answer routes (request Post ["parcels", "7"]),
    answer routes (request Get ["admin", "users", "grace", "parcels"]),
    answer routes (request Get ["admin", "users", "grace", "parcels"]).signed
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

test "links are printed from the same values" :=
  [
    Paths.event.link { id = ParcelId 7, seq = 2 },
    Paths.search.link { status = Some Booked },
    Paths.search.link { status = None },
    Paths.blank.link {}
  ]
    == ["/parcels/7/events/2", "/parcels?status=booked", "/parcels", "/parcels/new"]

test "a printed link reads back" :=
  (match Paths.event.read (request Get ["parcels", "7", "events", "2"]) with
    | Fits at => Paths.event.link at
    | _ => "")
    == "/parcels/7/events/2"

test "no route is unreachable" := Routes.unreachable routes == []
