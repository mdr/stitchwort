-- A type of known words or another (`@[json.other]`) is a column, a query parameter and a segment of an address by
-- one line, `Json.openSpelling`. The one value that is read back as a different one, a known word held by the
-- constructor for the rest, is refused by a column.
import Std (Bool, Http, Json, List, Map, Option, SafeNat, Spelling, Sql, Text)
import Std.Http (Hole, Path, Route)
import Std.Http.Method (Get)

@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases

instance Status.plain: Sql.Plain Status := Status.spelling.plain
instance Status.stored: Sql.Stored Status := Status.spelling.stored

test "a value is its word, and any text is read" :=
  Status.spelling.words == ["pending", "succeeded"]
    ∧ [Succeeded, Other "lost"].map Status.spelling.word == ["succeeded", "lost"]
    ∧ ["succeeded", "lost", "Pending"].map Status.spelling.read == [Succeeded, Other "lost", Other "Pending"]

@[sql]
type Refund = { id: Text, status: Status, before: Option Status }

type Desk = { refunds: List Refund }

def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)

def refund (id: Text) (status: Status): Refund := { id, status, before = None }

def withStatus (status: Option Status): Sql.Query Desk Refund := Refunds.table.all |> .whereGiven .status Sql.is status

def desk: Desk := { refunds = [refund "a" Pending, refund "b" (Other "lost"), refund "c" Succeeded] }

def found (status: Status): List Text := (withStatus (Some status)).rows desk |> .map .id

test "a condition is on the word, and a value that no column holds is found nowhere" :=
  [Pending, Other "lost", Other "pending"].map found == [["a"], ["b"], []]

test "the statement sends the word, and never a value that would be read as another" :=
  let sent := (status: Status) => (withStatus (Some status)).statement
  ((sent (Other "lost")).values, (sent Pending).values, (sent (Other "pending")).values)
    == ([Sql.Value.Words "lost"], [Sql.Value.Words "pending"], [])

test "a write of a known word held as another is refused, and nothing else is" :=
  [Pending, Other "lost", Other "", Other "pending"].map (status => (Refunds.table.insert (refund "d" status)).refused)
    == [None, None, None, Some (Sql.Clash.CantHold "refunds" "status" (Sql.Unheld.WordOfAnother "pending"))]

--| What was read from a text that a database can hold is a value that a column can hold.
theorem Status.storable ∀ (word: Text)
    (fits: Sql.Plain.ofText.fits word = True):
    Status.stored.fits (Status.spelling.read word) = True :=
  Status.spelling.fitsRead word fits

def Paths.refunds: Path (Option Status) := Path.from "refunds" |> .query (Hole.openSpelled "status" Status.spelling)

def Paths.withStatus: Path Status := Path.from "statuses" |> .hole (Hole.openSpelled "status" Status.spelling)

def routes: Http.Routes e := [
  Route.on Get Paths.refunds (status => Http.ok "${status}"),
  Route.on Get Paths.withStatus (status => Http.ok "${status}")
]

test "a query parameter and a segment" :=
  Paths.refunds.link (Some (Other "on hold")) == "/refunds?status=on%20hold"
    ∧ ["/refunds?status=pending", "/refunds?status=on%20hold", "/refunds?status=", "/refunds"].map (address =>
      Paths.refunds.parse address)
      == [Some (Some Pending), Some (Some (Other "on hold")), Some (Some (Other "")), Some None]
    ∧ ["/statuses/succeeded", "/statuses/lost", "/statuses/"].map (address => Paths.withStatus.parse address)
      == [Some Succeeded, Some (Other "lost"), None]
    ∧ routes.describe
      == ["GET /refunds ?status: pending|succeeded|Text", "GET /statuses/{status: pending|succeeded|Text}"]

--| A status that came from a text is read back from its address.
theorem Status.linkReadBack ∀ (word: Text):
    let hole := Hole.openSpelled "status" Status.spelling
    hole.readQuery (hole.show (Status.spelling.read word)) = Some (Status.spelling.read word) :=
  (Hole.openSpelledReadShow "status" Status.spelling _ (Status.spelling.readBack word)).left

test "a key of a map, by the mark" :=
  Json.encodeText ([(Succeeded, 2), (Other "lost", 1)].toMap: Map Status SafeNat) == "{\"succeeded\":2,\"lost\":1}"

-- Without `@[json]`, the words are a function's.
type Colour = | Red | Blue | Named (name: Text)

def Colour.spelling: Spelling.Open Colour :=
  Spelling.Open.of
    [Red, Blue]
    (match
      | Red => "red"
      | Blue => "blue"
      | Named name => name)
    Named
    cases

instance Colour.stored: Sql.Stored Colour := Colour.spelling.stored

test "a function's words" := ["blue", "teal"].map Colour.spelling.read == [Blue, Named "teal"]
