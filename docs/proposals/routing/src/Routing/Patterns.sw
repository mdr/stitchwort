--| Candidate C, "checked text": a route's address is written as text,
--| `"/parcels/{id:Nat}/events/{seq:Nat}"`, as in Go and axum, and the
--| compiler reads the text: the handler's type is computed from it, and a
--| malformed pattern doesn't compile. No macro: `Pattern.Handler` is an
--| ordinary function from a `Text` to a type.
namespace Routing.Patterns

import Std (List, Nat, Option, Text)
import Routing.Base (
  Booking,
  Delete,
  Fit,
  Fits,
  Fixed,
  Get,
  Handlers,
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
  Typed,
  UserId,
  answer,
  request
)

--| What a hole in a text pattern can hold. A pattern can't name a type of
--| the program's own, so the handler wraps: `ParcelId id`.
type Kind = | KNat | KText

def Kind.Value: Kind → Type
  | KNat => Nat
  | KText => Text

def Kind.name: Kind → Text
  | KNat => "Nat"
  | KText => "Text"

def Kind.read: (kind: Kind) → Text → Option kind.Value
  | KNat, text => text.toNat
  | KText, text => Some text

def Kind.show: (kind: Kind) → kind.Value → Text
  | KNat, n => Nat.toText n
  | KText, text => text

type Piece = | Lit (text: Text) | Var (name: Text) (kind: Kind)

def Piece.of (segment: Text): Piece := match segment.stripPrefix "{" with
  | None => Lit segment
  | Some opened =>
    match opened.stripSuffix "}" with
      | None => Lit segment
      | Some inside =>
        match (inside.split ':').toList with
          | [name] => Var name KText
          | [name, "Text"] => Var name KText
          | [name, "Nat"] => Var name KNat
          | _ => Lit segment

def Pattern.path (pattern: Text): Text := ((pattern.split '?').toList.head).getOr ""

--| The path's pieces: `"/parcels/{id:Nat}"` is `[Lit "parcels", Var "id" KNat]`.
def Pattern.pieces (pattern: Text): List Piece :=
  ((Pattern.path pattern).split '/').toList.filter (segment => ¬segment.isEmpty) |> .map Piece.of

--| The query parameters named after `?`, each optional: `"/parcels?status&limit"`.
def Pattern.asks (pattern: Text): List Text := match (pattern.split '?').toList with
  | [_, query] => (query.split '&').toList
  | _ => []

def Piece.fine: Piece → Bool
  | Lit text => ¬(text.contains "{" ∨ text.contains "}" ∨ text.contains ":")
  | Var name _ => ¬name.isEmpty

--| A pattern the compiler accepts: it starts with `/`, and each brace is a
--| whole segment `{name}`, `{name:Nat}` or `{name:Text}`.
def Pattern.Fine (pattern: Text): Prop := (pattern.startsWith "/" ∧ (Pattern.pieces pattern).all Piece.fine) = True

--| The handler a path wants: a function of its holes' values, in order.
def Takes: List Piece → Type → Type
  | [], h => h
  | [Lit _, ..rest], h => Takes rest h
  | [Var _ kind, ..rest], h => kind.Value → Takes rest h

--| A path's holes' values, as nested pairs.
def Args: List Piece → Type
  | [] => ()
  | [Lit _, ..rest] => Args rest
  | [Var _ kind, ..rest] => (kind.Value, Args rest)

def Pieces.read: (pieces: List Piece) → List Text → Option (Args pieces)
  | [], [] => Some ()
  | [], [_, .._] => None
  | [_, .._], [] => None
  | [Lit text, ..rest], [segment, ..more] => if segment == text then Pieces.read rest more else None
  | [Var _ kind, ..rest], [segment, ..more] =>
    match kind.read segment with
      | Some value => (Pieces.read rest more).map (args => (value, args))
      | None => None

def Pieces.print: (pieces: List Piece) → Args pieces → List Text
  | [], _ => []
  | [Lit text, ..rest], args => [text, ..Pieces.print rest args]
  | [Var _ kind, ..rest], (value, args) => [kind.show value, ..Pieces.print rest args]

--| A hole's value, printed and read back, is the value.
theorem Kind.readShow ∀ (kind: Kind) (value: kind.Value): kind.read (kind.show value) = Some value := match kind with
  | KNat => Text.toNatToText value
  | KText => byComputing

--| A printed address reads back as the values it was printed from, for every
--| path a pattern can describe: a link made from a route's pattern is always
--| an address that route takes, with the same holes' values.
theorem Pieces.readPrint ∀ (pieces: List Piece)
    (args: Args pieces):
    Pieces.read pieces (Pieces.print pieces args) = Some args :=
  match pieces, args with
    | [], () => byComputing
    | [Lit text, ..rest], args => rewrite Text.beqOfEq text text byComputing then Pieces.readPrint rest args
    | [Var _ kind, ..rest], (value, more) => rewrite Kind.readShow kind value, Pieces.readPrint rest more

def Pieces.apply: (pieces: List Piece) → Takes pieces h → Args pieces → h
  | [], handler, _ => handler
  | [Lit _, ..rest], handler, args => Pieces.apply rest handler args
  | [Var _ _, ..rest], handler, (value, args) => Pieces.apply rest (handler value) args

def Pieces.curry: (pieces: List Piece) → (Args pieces → h) → Takes pieces h
  | [], finish => finish ()
  | [Lit _, ..rest], finish => Pieces.curry rest finish
  | [Var _ _, ..rest], finish => value => Pieces.curry rest (args => finish (value, args))

--| What the query parameters add to a handler: an `Option Text` each.
def Asks: List Text → Type → Type
  | [], h => h
  | [_, ..rest], h => Option Text → Asks rest h

@[noReceiver]
def Asks.apply: (names: List Text) → Asks names h → List (Text, Text) → h
  | [], handler, _ => handler
  | [name, ..rest], handler, query => Asks.apply rest (handler (query.lookup name)) query

def Pattern.Handler (pattern: Text) (h: Type): Type := Takes (Pattern.pieces pattern) (Asks (Pattern.asks pattern) h)

def Piece.segment: Piece → Segment
  | Lit text => Fixed text
  | Var name kind => Typed name kind.name (text => (kind.read text).isSome)

def Route.on (method: Method) (pattern: Text)
    [auto fine: Pattern.Fine pattern]
    (handler: Pattern.Handler pattern h):
    Route h :=
  {
    method,
    shape = (Pattern.pieces pattern).map Piece.segment,
    extras = (Pattern.asks pattern).map (name => "?${name}"),
    run = request =>
      match Pieces.read (Pattern.pieces pattern) request.path with
        | Some args =>
          Fits (Asks.apply (Pattern.asks pattern) (Pieces.apply (Pattern.pieces pattern) handler args) request.query)
        | None => NoFit
  }

--| The address a pattern stands for, as a function of its holes' values.
def Link.to (pattern: Text) [auto fine: Pattern.Fine pattern]: Takes (Pattern.pieces pattern) Text :=
  Pieces.curry (Pattern.pieces pattern) (args => "/" ++ (Pieces.print (Pattern.pieces pattern) args |> Text.join '/'))

-- The body and the query's types are the handler's business here.

def taking (read: Text → Option a) (kind: Text) (handler: a → Request → Response) (request: Request): Response :=
  match read request.body with
    | Some value => handler value request
    | None => { status = 400, body = "the body is not a ${kind}" }

def listing (asked: Option Text) (request: Request): Response := match asked with
  | None => Handlers.list None request
  | Some text =>
    match Status.read text with
      | Some status => Handlers.list (Some status) request
      | None => { status = 400, body = "status is not a Status" }

def admin: List (Route (UserId → Request → Response)) := [
  Route.on Get "/users/{user}/parcels" (user admin => Handlers.parcelsOf admin (UserId user)),
  Route.on Post "/parcels/{id:Nat}/refund" (id admin => Handlers.refund admin (ParcelId id))
]

def routes: List (Route (Request → Response)) := [
  Route.on Post "/quotes" (taking Booking.read "Booking" Handlers.quote),
  Route.on Post "/parcels" (taking Booking.read "Booking" Handlers.book),
  Route.on Get "/parcels?status" listing,
  Route.on Get "/parcels/new" Handlers.blank,
  Route.on Get "/parcels/{id:Nat}" (id => Handlers.show (ParcelId id)),
  Route.on Get "/parcels/{id:Nat}/events/{seq:Nat}" (id seq => Handlers.event (ParcelId id) seq),
  Route.on Delete "/parcels/{id:Nat}" (id => Handlers.cancel (ParcelId id)),
  ..Routes.under "admin" (Routes.behindSignIn admin)
]

test "the routes, listed" :=
  Routes.describe routes
    == ["POST /quotes", "POST /parcels", "GET /parcels ?status", "GET /parcels/new", "GET /parcels/{id: Nat}",
      "GET /parcels/{id: Nat}/events/{seq: Nat}", "DELETE /parcels/{id: Nat}",
      "GET /admin/users/{user: Text}/parcels signed in", "POST /admin/parcels/{id: Nat}/refund signed in"]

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

test "links are printed from the same text" :=
  [Link.to "/parcels/{id:Nat}/events/{seq:Nat}" 7 2, Link.to "/parcels/new"] == ["/parcels/7/events/2", "/parcels/new"]

test "no route is unreachable" := Routes.unreachable routes == []
