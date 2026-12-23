--| Candidate A, "pipes": a path is a value built with `|> .at` and `|> .hole`,
--| and its type says what the handler takes, in order. The same value prints
--| a link. This is http.md §5.3 with the query, the body and links added.
namespace Routing.Pipes

import Std (List, Nat, Option, Text)
import Routing.Base (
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
  request,
  Booked
)

--| An address being printed: its path so far and its query.
type Link = { segments: List Text, query: List (Text, Text) }

def Link.text (link: Link): Text :=
  let path := "/" ++ (link.segments |> Text.join '/')
  if link.query.isEmpty then path
  else path ++ "?" ++ (link.query.map (pair => pair.fst ++ "=" ++ pair.snd) |> Text.join '&')

--| A path pattern. `f` is the function it wants (of its holes' values, in
--| order) and `h` what is left once they are all given: a handler when
--| reading a request, the address's text when printing a link.
type Path (f: Type) (h: Type) = {
  shape: List Segment,
  extras: List Text,
  feed: f → Request → List Text → Fit (h, List Text),
  print: (Link → h) → f
}

def Path.root: Path h h := {
  shape = [],
  extras = [],
  feed = handler _ segments => Fits (handler, segments),
  print = finish => finish { segments = [], query = [] }
}

--| A fixed segment.
def Path.at (path: Path f g) (name: Text): Path f g := {
  shape = path.shape ++ [Fixed name],
  extras = path.extras,
  feed = handler request segments =>
    match path.feed handler request segments with
      | Fits (next, [segment, ..rest]) => if segment == name then Fits (next, rest) else NoFit
      | Fits _ => NoFit
      | Refused why => Refused why
      | NoFit => NoFit,
  print = finish => path.print (link => finish { link | segments = link.segments ++ [name] })
}

--| A segment read as an `a`, which the handler takes next. A segment that
--| doesn't read is not this route's address (a 404).
def Path.hole (path: Path f (a → g)) (hole: Hole a): Path f g := {
  shape = path.shape ++ [Segment.of hole],
  extras = path.extras,
  feed = handler request segments =>
    match path.feed handler request segments with
      | Fits (next, [segment, ..rest]) =>
        match hole.read segment with
          | Some value => Fits (next value, rest)
          | None => NoFit
      | Fits _ => NoFit
      | Refused why => Refused why
      | NoFit => NoFit,
  print = finish => path.print (link => value => finish { link | segments = link.segments ++ [hole.show value] })
}

--| A query parameter that may be absent: the handler takes an `Option a`.
--| One that is there and doesn't read is a 400. It comes after the path's
--| last segment: with segments left over, the address is another route's,
--| and must not be refused here.
def Path.query (path: Path f (Option a → g)) (hole: Hole a): Path f g := {
  shape = path.shape,
  extras = path.extras ++ ["?${hole.name}: ${hole.kind}"],
  feed = handler request segments =>
    match path.feed handler request segments with
      | Fits (_, [_, .._]) => NoFit
      | Fits (next, rest) =>
        match request.query.lookup hole.name with
          | None => Fits (next None, rest)
          | Some text =>
            match hole.read text with
              | Some value => Fits (next (Some value), rest)
              | None => Refused "${hole.name} is not a ${hole.kind}"
      | Refused why => Refused why
      | NoFit => NoFit,
  print = finish =>
    path.print (link =>
      value =>
        finish
          (match value with
            | Some given => { link | query = link.query ++ [(hole.name, hole.show given)] }
            | None => link))
}

--| The request's body, read as an `a` that the handler takes; a body that
--| doesn't read is a 400. A link has no body, so printing takes no value.
def Path.body (path: Path f (a → g)) (kind: Text) (read: Text → Option a): Path f g := {
  shape = path.shape,
  extras = path.extras ++ ["body: ${kind}"],
  feed = handler request segments =>
    match path.feed handler request segments with
      | Fits (_, [_, .._]) => NoFit
      | Fits (next, rest) =>
        match read request.body with
          | Some value => Fits (next value, rest)
          | None => Refused "the body is not a ${kind}"
      | Refused why => Refused why
      | NoFit => NoFit,
  print = finish => path.print (link => _ => finish link)
}

def Route.on (method: Method) (path: Path f h) (handler: f): Route h := {
  method,
  shape = path.shape,
  extras = path.extras,
  run = request =>
    match path.feed handler request request.path with
      | Fits (found, []) => Fits found
      | Fits _ => NoFit
      | Refused why => Refused why
      | NoFit => NoFit
}

--| The address a path stands for, as a function of its holes' values.
def Path.link (path: Path f Text): f := path.print Link.text

-- The parcel service's addresses, each written once and used twice: by the
-- route table below and by whoever prints a link.

def Paths.quotes: Path h h := Path.root |> .at "quotes"

def Paths.parcels: Path h h := Path.root |> .at "parcels"

def Paths.search: Path (Option Status → h) h := Paths.parcels |> .query Status.hole

def Paths.blank: Path h h := Paths.parcels |> .at "new"

def Paths.parcel: Path (ParcelId → h) h := Paths.parcels |> .hole ParcelId.hole

def Paths.event: Path (ParcelId → Nat → h) h := Paths.parcel |> .at "events" |> .hole (Hole.nat "seq")

def Paths.parcelsOf: Path (UserId → h) h := Path.root |> .at "users" |> .hole UserId.hole |> .at "parcels"

def Paths.refund: Path (ParcelId → h) h := Paths.parcel |> .at "refund"

def Booking.body (path: Path f (Booking → g)): Path f g := path.body "Booking" Booking.read

def admin: List (Route (UserId → Request → Response)) := [
  Route.on Get Paths.parcelsOf (user admin => Handlers.parcelsOf admin user),
  Route.on Post Paths.refund (id admin => Handlers.refund admin id)
]

def routes: List (Route (Request → Response)) := [
  Route.on Post (Paths.quotes |> Booking.body) Handlers.quote,
  Route.on Post (Paths.parcels |> Booking.body) Handlers.book,
  Route.on Get Paths.search Handlers.list,
  Route.on Get Paths.blank Handlers.blank,
  Route.on Get Paths.parcel Handlers.show,
  Route.on Get Paths.event Handlers.event,
  Route.on Delete Paths.parcel Handlers.cancel,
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
  [Paths.event.link (ParcelId 7) 2, Paths.search.link (Some Booked), Paths.search.link None, Paths.blank.link]
    == ["/parcels/7/events/2", "/parcels?status=booked", "/parcels", "/parcels/new"]

test "no route is unreachable" := Routes.unreachable routes == []

--| A hole that reads any text, put before a fixed segment, hides it.
def hidden: List (Route (Request → Response)) := [
  Route.on Get (Path.root |> .at "users" |> .hole UserId.hole) (user request => { status = 200, body = user.value }),
  Route.on Get (Path.root |> .at "users" |> .at "me") (request => { status = 200, body = "me" })
]

test "a hidden route is found" := Routes.unreachable hidden == [("GET /users/me", "GET /users/{user: UserId}")]

--| The compiler's word, not a test's, that every route can answer: a list
--| with a hidden route in it (such as `hidden`) fails this by computing.
theorem everyRouteReachable: Routes.unreachable routes = [] := byComputing
