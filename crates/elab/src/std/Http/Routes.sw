import Http.Method (Get, Post)
import Http.Segment (Fixed, Typed)
import Http.Fit (Fits, Refused, NoFit)
import Http.Found (Handler, BadRequest, WrongMethod, NoSuchPath)
import Described.Shape (SNat, SCount, SMap, SText, SFormatted, SWords, SOpenWords, SBool, SRecord, SUnion, SByHand)
import Described.Written (Digits)

--| Routes: which function answers which address, as a list of values.
--|
--|   import Std (Http)
--|   import Std.Http (Hole, Path, Route)
--|   import Std.Http.Method (Get, Post)
--|
--|   def Paths.zone: Path Nat := Path.from "zones" |> .hole (Hole.nat "id")
--|
--|   def routes: Http.Routes e := [
--|     Route.on Post (Path.from "quotes" |> .body Ask) (ask => Http.ok (quote ask)),
--|     Route.on Get Paths.zone (id => Http.ok (zoneRate id))
--|   ]
--|
--|   test "a zone" := Http.answer routes.respond (Http.Test.get "/zones/2") == Http.ok …
--|
--| A path is built with pipes: [`Http.Path.from`] starts one, and `.at`,
--| `.hole`, `.query`, `.queryAll`, `.body` and `.form` extend it. Its type says what its holes
--| hold, in order: `Path Nat`, `Path (ParcelId, Nat)`. The handler takes
--| exactly that, and `Paths.zone.link 2` prints `/zones/2` from the same
--| value, so a link can't go stale.
--|
--| [`Http.Routes.respond`] turns the list into the function
--| [`Http.answer`] and a server run. Routes are tried in order. An address
--| no route has is a 404, an address whose routes take other methods a 405
--| with `allow`, and a query or body that doesn't read a 400: all thrown
--| [`Http.ApiError`]s, so every refusal has one body. A list in which one
--| route hides another doesn't compile ([`Http.Routes.hidden`]).
--|
--| A `Get` route answers `HEAD` as well ([`Http.Routes.find`]): a server
--| must take both (RFC 9110 §9.1).
-- (docs/proposals/routing.md, candidate A; D4178, D4183)

--| How one piece of an address (a path segment, a query value) is read as
--| an `a` and printed back. `name` and `kind` are what a listing calls it:
--| `{id: ParcelId}`. `expects` is what a client is told the hole takes when
--| a query value doesn't read, in words for somebody who never saw the
--| program: `a whole number`. `anyText` says that `read` takes every text, which is
--| what lets [`Http.Routes.hidden`] see that the hole hides a fixed segment
--| after it. `readQuery` is how a query value is read, where that differs
--| from a segment: `?q=` is an empty text, and no segment is one.
type Http.Hole (a: Type) = {
  name: Text,
  kind: Text,
  expects: Text,
  anyText: Bool,
  read: Text → Option a,
  readQuery: Text → Option a := read,
  show: a → Text,
  -- What `show` writes, for a description of the service (`Http.OpenApi`):
  -- a number's digits, a day's form or any text.
  shape: Described.Shape := SText
}

--| Whether a text can be a segment of an address: any but the empty
--| text, `.` and `..`. A reader refuses a path with one of those in it
--| ([`Http.Target.read`]), or takes the empty one for the slash at a
--| path's end, so no escape writes them.
def Http.Link.isSegment (text: Text): Bool := text != "" ∧ text != "." ∧ text != ".."

--| A hole that takes any text that can be a segment
--| ([`Http.Link.isSegment`]): `Hole.text "name"`. So `/users/` isn't
--| `/users/{name}` with an empty name: it is its own address, and 404
--| unless a route is given it. As a query parameter it takes every text: a
--| search form left empty sends `?q=`, which is `Some ""`, as `?q` is, and
--| no `q` at all is `None`.
def Http.Hole.text (name: Text): Http.Hole Text := {
  name,
  kind = "Text",
  expects = "text",
  anyText = True,
  read = text => if Http.Link.isSegment text then Some text else None,
  readQuery = text => Some text,
  show = text => text
}

--| The number `text` writes, if it writes it the one way [`Nat.toText`]
--| does: `"7"` is 7, and `"07"` is no number, so that an address has one
--| spelling.
def Http.Hole.readNat (text: Text): Option Nat :=
  text.toNat.flatMap (number => if number.toText == text then Some number else None)

--| A hole that takes a number written in digits, with no zero in front:
--| `Hole.nat "id"`. `/zones/7` fits and `/zones/07` doesn't.
def Http.Hole.nat (name: Text): Http.Hole Nat := {
  name,
  kind = "Nat",
  expects = "a whole number",
  anyText = False,
  read = Http.Hole.readNat,
  show = Nat.toText,
  shape = SNat Digits
}

--| A hole that takes `true` or `false`, written exactly so:
--| `Hole.bool "available"` reads `?available=true`. `True`, `1` and `yes`
--| aren't this hole's.
def Http.Hole.bool (name: Text): Http.Hole Bool := {
  name,
  kind = "Bool",
  expects = "true or false",
  anyText = False,
  read = text =>
    if text == "true" then Some True
    else if text == "false" then Some False
    else None,
  show = value => if value then "true" else "false",
  shape = SBool
}

--| A hole that takes a day as [`Date.text`] writes it, of the years 1 to
--| 9999: `Hole.date "day"` reads `/rota/2026-12-24`. `2026-2-3`,
--| `24/12/2026` and a day no month has, `2026-02-30`, aren't this hole's.
--| A date outside those years has a link that isn't read back.
def Http.Hole.date (name: Text): Http.Hole Date := {
  name,
  kind = "Date",
  expects = "a day such as 2026-12-24",
  anyText = False,
  read = Date.read,
  show = Date.text,
  shape = SFormatted "date"
}

--| The moment `text` writes, if it writes it the one way [`Instant.text`]
--| does, so that an address has one spelling: in UTC with a `Z`, and with a
--| fraction of the second only where it isn't 0, in three digits or six.
def Http.Hole.readInstant (text: Text): Option Instant :=
  (Instant.read text).flatMap (instant => if instant.text == text then Some instant else None)

--| A hole that takes a moment in the one way [`Instant.text`] writes it, of
--| the years 1 to 9999: `Hole.instant "from"` reads
--| `?from=2026-12-24T14:08:01Z`. Another spelling of the same moment isn't
--| this hole's: `2026-12-24T15:08:01+01:00`, or a fraction that is 0,
--| `2026-12-24T14:08:01.000Z`, which is what JavaScript's `toISOString`
--| writes. For a hole that takes all of them, and prints this one:
--| `(Hole.text "from").refine "Instant" Instant.read Instant.text`. A
--| moment outside those years has a link that isn't read back.
def Http.Hole.instant (name: Text): Http.Hole Instant := {
  name,
  kind = "Instant",
  expects = "a moment in UTC such as 2026-12-24T14:08:01Z, with a fraction only if it isn't 0 (.500 or .000250)",
  anyText = False,
  read = Http.Hole.readInstant,
  show = Instant.text,
  shape = SFormatted "date-time"
}

--| A hole for a program's own type that wraps another:
--| `(Hole.nat "id").as "ParcelId" ParcelId (.value)`. `kind` is the name a
--| listing shows; `unwrap` must undo `wrap`, or links won't read back. A
--| client is told it expects what `hole` does, since it reads the same texts.
def Http.Hole.as (hole: Http.Hole a) (kind: Text) (wrap: a → b) (unwrap: b → a): Http.Hole b := {
  name = hole.name,
  kind,
  expects = hole.expects,
  anyText = hole.anyText,
  read = text => (hole.read text).map wrap,
  readQuery = text => (hole.readQuery text).map wrap,
  show = hole.show ∘ unwrap,
  shape = hole.shape
}

--| A hole for a type that only some of another's values are:
--| `(Hole.text "code").refine "Colour" Colour.read Colour.hex`. For a closed
--| set of words, [`Http.Hole.spelled`]. A segment
--| `read` refuses isn't this hole's. A client is told it expects `a Status`:
--| the kind, which is the only name the hole has for what it takes.
def Http.Hole.refine (hole: Http.Hole a) (kind: Text) (read: a → Option b) (show: b → a): Http.Hole b := {
  name = hole.name,
  kind,
  expects = "a ${kind}",
  anyText = False,
  read = text => (hole.read text).flatMap read,
  readQuery = text => (hole.readQuery text).flatMap read,
  show = hole.show ∘ show,
  shape = hole.shape
}

--| The words of a spelling that no segment of an address can be, each as a
--| fault: the empty one, `.` and `..` ([`Http.Link.isSegment`]).
def Http.Hole.wordFaults (spelling: Spelling a): List Text :=
  spelling.words.filter (word => !(Http.Link.isSegment word))
    |> .map (word => "${Show.quoteText word} is a word of the spelling, and no segment of an address can be written so")

--| A hole that takes one of the words of a [`Spelling`]: `Hole.spelled
--| "sort" Sort.spelling` reads `?sort=name`. Any other text isn't this
--| hole's, and as a query parameter it is a 400 that lists the words:
--| `sort: expected "name" or "changed", got 'size'`. The words stand for
--| the kind in a listing, `{sort: name|changed}`, and are the `enum` of an
--| OpenAPI document. What it shows it reads back ([`Spelling.readWord`]).
--| A spelling with a word that can't be a segment is refused where the
--| hole is written ([`Http.Hole.wordFaults`]).
def Http.Hole.spelled (name: Text) (spelling: Spelling a)
    [auto segments: Http.Hole.wordFaults spelling = []]:
    Http.Hole a :=
  {
    name,
    kind = spelling.words.joinWith "|",
    expects = Spelling.listed spelling.words,
    anyText = False,
    read = spelling.read,
    show = spelling.word,
    shape = SWords None spelling.words
  }

--| A hole that takes one of the known words of a [`Spelling.Open`] or any
--| other text: `Hole.openSpelled "status" Status.spelling` reads
--| `?status=pending` as `Pending` and `?status=lost` as `Other "lost"`. So a
--| misspelt word is no error, as it is for [`Http.Hole.spelled`]. As a
--| segment it takes what [`Http.Hole.text`] does. A listing shows the words
--| and that others are taken, `{status: pending|succeeded|Text}`, and an
--| OpenAPI document gives them as examples. A value that was read is read
--| back from what the hole shows ([`Http.Hole.openSpelledReadShow`]).
def Http.Hole.openSpelled (name: Text) (spelling: Spelling.Open a): Http.Hole a := {
  name,
  kind = spelling.words ++ ["Text"] |> .joinWith "|",
  expects = "text",
  anyText = True,
  read = text => if Http.Link.isSegment text then Some (spelling.read text) else None,
  readQuery = text => Some (spelling.read text),
  show = spelling.word,
  shape = SOpenWords None spelling.words
}

--| One piece of a route's path, as data. A `Typed` piece keeps its reader's
--| verdict on a text (`takes`), so routes can be compared without running
--| handlers.
type Http.Segment =
  | Fixed (text: Text)
  | Typed (name: Text) (kind: Text) (anyText: Bool) (takes: Text → Bool) (shape: Described.Shape)

--| The segment a hole reads.
def Http.Segment.of (hole: Http.Hole a): Http.Segment :=
  Typed hole.name hole.kind hole.anyText (text => (hole.read text).isSome) hole.shape

--| As a listing writes it: `parcels`, `{id: ParcelId}`.
def Http.Segment.shown: (segment: Http.Segment) → Text
  | Fixed text => text
  | Typed name kind _ _ _ => "{${name}: ${kind}}"

--| Whether every text `later` takes, `segment` takes too, judged from the
--| two alone: a hole covers a fixed segment it reads, and a hole of its own
--| kind; a hole that takes any text covers everything.
def Http.Segment.covers (segment later: Http.Segment): Bool := match segment, later with
  | Fixed a, Fixed b => a == b
  | Fixed _, Typed _ _ _ _ _ => False
  | Typed _ _ _ takes _, Fixed b => takes b
  | Typed _ kind anyText _ _, Typed _ other _ _ _ => anyText ∨ kind == other

--| An address being printed: its segments and its query, not yet encoded.
type Http.Link = { segments: List Text, query: List (Text, Text) }

--| `text` with every character but letters, digits, `-`, `.`, `_` and `~`
--| written as `%` and two capital hex digits for each of its UTF-8 bytes
--| (RFC 3986 §2.1, §2.3): `"a b/é"` is `a%20b%2F%C3%A9`. So a segment's `/`
--| and a query value's `&` can't be taken for the address's own.
def Http.Link.encode (text: Text): Text :=
  let hex := (value: Nat) => ("0123456789ABCDEF".toList.get value).getOrElse '0'
  Text.fromList
    (text.toList.flatMap (char =>
      if char.isAsciiAlphanumeric ∨ char == '-' ∨ char == '.' ∨ char == '_' ∨ char == '~' then [char]
      else (Char.utf8 char).flatMap (byte => ['%', hex (byte / 16), hex (byte % 16)])))

--| A path's segment as an address writes it: as [`Http.Link.encode`], but
--| with `!$&'()*+,;=:@` as themselves too, which mean nothing special
--| inside a segment (RFC 3986 §2.2, §3.3): `"a b/c@d"` is `a%20b%2Fc@d`.
--| A server reads this spelling and its equivalents, `%40` for `@`
--| ([`Http.Target.read`]).
def Http.Link.encodeSegment (text: Text): Text :=
  Text.fromList
    (text.toList.flatMap (char =>
      if char ∈ "!$&'()*+,;=:@".toList then [char] else (Http.Link.encode (Text.fromList [char])).toList))

--| The address as text, percent-encoded: `/parcels/7?status=booked`.
def Http.Link.text (link: Http.Link): Text :=
  let path := "/" ++ (link.segments.map Http.Link.encodeSegment |> Text.join '/')
  if link.query.isEmpty then path
  else
    path
      ++ "?"
      ++ (link.query.map (pair => Http.Link.encode pair.fst ++ "=" ++ Http.Link.encode pair.snd) |> Text.join '&')

--| What a path makes of a request: it fits, the address is its own but the
--| request is wrong (a refusal to throw), or the address isn't this path's.
type Http.Fit (a: Type) =
  | Fits (found: a)
  | Refused (error: Http.ApiError)
  | NoFit

--| What the path found, if the request fitted.
def Http.Fit.found: (fit: Http.Fit a) → Option a := match some | Fits found => found

--| The refusal, if the address was the path's own and the request wrong.
def Http.Fit.refusal: (fit: Http.Fit a) → Option Http.ApiError := match some | Refused error => error

--| Whether the address was the path's own: it fitted, or was refused.
def Http.Fit.onPath: (fit: Http.Fit a) → Bool
  | NoFit => False
  | _ => True

--| A query parameter a path reads, as data: its name, what a listing calls
--| its kind, and the shape of what is written for it.
type Http.QueryHole = { name: Text, kind: Text, shape: Described.Shape }

--| A path with holes: `a` is what they hold, in order (`Path Nat`,
--| `Path (ParcelId, Nat)`). Made from a [`Http.FixedPath`] by `.hole`,
--| `.query`, `.body`, `.form` or `.request`. A route's handler takes an `a`
--| ([`Http.Route.on`]), [`Http.Path.link`] prints an address from one, and
--| [`Http.Request.to`] makes the request that the path reads one back from.
--|
--| Each hole after the first makes a pair of what was there and its own
--| value, so the values of many holes nest to the left: three are a
--| `Path ((a, b), c)`, and four a `Path (((a, b), c), d)`, whose handler
--| takes `(((a, b), c), d) => …`. From the third hole on, or for two of one
--| type side by side, a record of your own reads better, with each hole
--| tied to its field by name: [`Http.Path.of`].
type Http.Path (a: Type) = {
  shape: List Http.Segment,
  -- The query parameters it reads and its body's shape: for a listing, and a description of the service.
  queryHoles: List Http.QueryHole,
  bodyKind: Option Described.Shape,
  -- Whether that body is a form's fields ([`Http.Path.ofForm`]) and not JSON.
  bodyIsForm: Bool := False,
  -- Reads from the segments not yet used, giving back those left over.
  read: Http.Request → List Text → Http.Fit (a, List Text),
  -- Whatever it refuses, it refuses with 400: what lets a theorem about a
  -- whole service say what a refusal can't be ([`Http.Route.onKeeps`]).
  refusesBadly: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) (refused: read request segments
    = Refused error) => error.status = Http.Status.badRequest,
  -- Puts what the holes hold into a request being made: segments and query after those there, the body in place.
  print: a → Http.Request → Http.Request,
  -- What the path reads that its address, query and body don't show, in words: a `.request`. Such a path is no
  -- [`Http.Endpoint`]'s.
  hides: List Text := []
}

--| A path with no holes: `/`, `/parcels/new`. Made with [`Http.Path.from`]
--| and `.at`.
type Http.FixedPath = { segments: List Text }

--| The path `/`.
def Http.Path.root: Http.FixedPath := { segments = [] }

--| Why this can't be a fixed segment of a path, in words, or `[]`. A
--| segment is one piece of an address, so a `/` or a `?` in it would be sent
--| as `%2F` or `%3F`, an address that no API has and that looks right in the
--| program.
def Http.Link.segmentFaults (segment: Text): List Text := [
  if segment == "" => "a segment isn't empty: .slash ends the address in a slash",
  if segment ∈ [".", ".."] => "no address has a segment ${segment}",
  if segment.contains
      "/" => "${Json.encodeText segment} has a slash in it: .at adds a segment, and .slash ends the address in a slash",
  if segment.contains "?" => "${Json.encodeText segment} has a ? in it: .query adds a parameter"
]

--| Starts a path at a fixed segment: `Path.from "parcels"` is `/parcels`.
--| One segment: `Path.from "v1/parcels"` doesn't compile, and is
--| `Path.from "v1" |> .at "parcels"`.
def Http.Path.from (segment: Text) [auto whole: Http.Link.segmentFaults segment = []]: Http.FixedPath :=
  { segments = [segment] }

--| The path with one more fixed segment.
def Http.FixedPath.at (path: Http.FixedPath) (segment: Text)
    [auto whole: Http.Link.segmentFaults segment = []]:
    Http.FixedPath :=
  { segments = path.segments ++ [segment] }

--| The path with a slash at its end, for an API whose addresses have one:
--| `Path.from "items" |> .slash` is `/items/`, which is another address than
--| `/items`. `/` stays `/`.
def Http.FixedPath.slash (path: Http.FixedPath): Http.FixedPath :=
  if path.segments.isEmpty then path else { segments = path.segments ++ [""] }

--| The address: `(Path.from "parcels" |> .at "new").link` is `/parcels/new`.
def Http.FixedPath.link (path: Http.FixedPath): Text := Http.Link.text { segments = path.segments, query = [] }

--| The segments left once `prefix` is taken from the front, if it is there.
def Http.Path.strip: (prefix: List Text) → (segments: List Text) → Option (List Text)
  | [], segments => Some segments
  | [first, ..rest], [first, ..segments] => Http.Path.strip rest segments
  | [_, .._], _ => None

--| How a fixed path reads: its segments, then whatever is left.
def Http.FixedPath.reads (path: Http.FixedPath) (request: Http.Request) (segments: List Text):
    Http.Fit ((), List Text) :=
  match Http.Path.strip path.segments segments with
    | Some rest => Fits ((), rest)
    | None => NoFit

--| A fixed path refuses nothing.
theorem Http.FixedPath.readsNeverRefuses ∀ (path: Http.FixedPath) (request: Http.Request)
    (segments: List Text) (error: Http.ApiError):
    path.reads request segments ≠ Refused error :=
  refused =>
    match Http.Path.strip path.segments segments, refused with
      | Some _, refused => cases
      | None, refused => cases

--| A fixed path as a path that holds nothing.
def Http.FixedPath.path (path: Http.FixedPath): Http.Path () := {
  shape = path.segments.map Fixed,
  queryHoles = [],
  bodyKind = None,
  read = path.reads,
  refusesBadly = request segments error refused =>
    (Http.FixedPath.readsNeverRefuses path request segments error refused).impossible,
  print = _ request => { request | path = request.path ++ path.segments }
}

--| How a hole reads a segment of the address: the first one left.
def Http.Hole.readsSegment (hole: Http.Hole a) (request: Http.Request): (segments: List Text) → Http.Fit (a, List Text)
  | [segment, ..rest] =>
    match hole.read segment with
      | Some value => Fits (value, rest)
      | None => NoFit
  | [] => NoFit

--| A segment hole refuses nothing: a segment that doesn't read is another
--| route's address.
theorem Http.Hole.readsSegmentNeverRefuses ∀ (hole: Http.Hole a) (request: Http.Request)
    (segments: List Text) (error: Http.ApiError):
    hole.readsSegment request segments ≠ Refused error :=
  refused =>
    match segments, refused with
      | [segment, ..rest], refused =>
        match hole.read segment, refused with
          | Some _, refused => cases
          | None, refused => cases
      | [], refused => cases

--| A path of one segment, read by `hole`.
def Http.Path.ofHole (hole: Http.Hole a): Http.Path a := {
  shape = [Http.Segment.of hole],
  queryHoles = [],
  bodyKind = None,
  read = hole.readsSegment,
  refusesBadly = request segments error refused =>
    (Http.Hole.readsSegmentNeverRefuses hole request segments error refused).impossible,
  print = value request => { request | path = request.path ++ [hole.show value] }
}

--| The refusal of a query parameter whose value `text` isn't one of the
--| hole's: 400, `bad_query`.
def Http.Hole.badQuery (hole: Http.Hole a) (text: Text): Http.ApiError := {
  status = Http.Status.badRequest,
  code = "bad_query",
  message = "${hole.name}: expected ${hole.expects}, got '${text}'",
  details = JObject []
}

--| How a hole reads the query parameter of its name, once the address
--| has ended.
def Http.Hole.readsQuery (hole: Http.Hole a) (request: Http.Request):
    (segments: List Text) → Http.Fit (Option a, List Text)
  | [_, .._] => NoFit
  | [] =>
    match request.query.lookup hole.name with
      | None => Fits (None, [])
      | Some text =>
        match hole.readQuery text with
          | Some value => Fits (Some value, [])
          | None => Refused (hole.badQuery text)

--| A query parameter that doesn't read is refused with 400.
theorem Http.Hole.readsQueryRefusesBadly ∀ (hole: Http.Hole a) (request: Http.Request)
    (segments: List Text) (error: Http.ApiError)
    (refused: hole.readsQuery request segments = Refused error):
    error.status = Http.Status.badRequest :=
  match segments, refused with
    | [_, .._], refused => cases
    | [], refused =>
      match request.query.lookup hole.name, refused with
        | None, refused => cases
        | Some text, refused =>
          match hole.readQuery text, refused with
            | Some _, refused => cases
            | None, refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)

--| A path of no segments that reads the query parameter `hole.name`. It
--| fits only where the address has ended: with segments left the address is
--| another route's, and mustn't be refused here.
def Http.Path.ofQuery (hole: Http.Hole a): Http.Path (Option a) := {
  shape = [],
  queryHoles = [{ name = hole.name, kind = hole.kind, shape = hole.shape }],
  bodyKind = None,
  read = hole.readsQuery,
  refusesBadly = Http.Hole.readsQueryRefusesBadly hole,
  print = value request =>
    match value with
      | Some given => { request | query = request.query ++ [(hole.name, hole.show given)] }
      | None => request
}

--| Every one of these texts as the hole reads a query value, or the first
--| it doesn't.
def Http.Hole.readEach (hole: Http.Hole a): (texts: List Text) → Result (List a) Text
  | [] => Ok []
  | [text, ..rest] =>
    match hole.readQuery text with
      | None => Err text
      | Some value => (hole.readEach rest).map (values => [value, ..values])

--| How a hole reads every query parameter of its name, in the order they
--| were sent, once the address has ended.
def Http.Hole.readsQueries (hole: Http.Hole a) (request: Http.Request):
    (segments: List Text) → Http.Fit (List a, List Text)
  | [_, .._] => NoFit
  | [] =>
    match hole.readEach (request.query.filter (.fst == hole.name) |> .map (.snd)) with
      | Ok values => Fits (values, [])
      | Err text => Refused (hole.badQuery text)

--| One of several query parameters that doesn't read is refused with 400.
theorem Http.Hole.readsQueriesRefusesBadly ∀ (hole: Http.Hole a) (request: Http.Request)
    (segments: List Text) (error: Http.ApiError)
    (refused: hole.readsQueries request segments = Refused error):
    error.status = Http.Status.badRequest :=
  match segments, refused with
    | [_, .._], refused => cases
    | [], refused =>
      match hole.readEach (request.query.filter (.fst == hole.name) |> .map (.snd)), refused with
        | Ok _, refused => cases
        | Err text, refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)

--| A path of no segments that reads every query parameter `hole.name`:
--| `?state=sent&state=draft` is a list of two, and none is the empty list.
--| A listing writes its kind in brackets, and its shape is a list of the
--| hole's. Like [`Http.Path.ofQuery`] it fits only where the address has
--| ended.
def Http.Path.ofQueries (hole: Http.Hole a): Http.Path (List a) := {
  shape = [],
  queryHoles = [{ name = hole.name, kind = "[${hole.kind}]", shape = Described.Shape.SList hole.shape }],
  bodyKind = None,
  read = hole.readsQueries,
  refusesBadly = Http.Hole.readsQueriesRefusesBadly hole,
  print = values request => { request | query = request.query ++ values.map (value => (hole.name, hole.show value)) }
}

--| What a listing calls a body of this shape: the type's name for a record,
--| a union or a marked type of words, and `JSON` for anything else.
def Http.Hole.bodyKind: (shape: Described.Shape) → Text
  | SRecord name _ => name
  | SUnion name _ _ => name
  | SWords (Some name) _ => name
  | SOpenWords (Some name) _ => name
  | SCount _ _ => "JSON"
  | SByHand item => Http.Hole.bodyKind item
  | _ => "JSON"

--| A body that doesn't read as an `a` is refused with 400.
theorem Http.Request.jsonRefusesBadly ∀ (request: Http.Request) (a: Type)
    [auto codec: Json.Codec a] (error: Http.ApiError)
    (refused: Throw.toResult (() => request.json a) = Err error):
    error.status = Http.Status.badRequest :=
  cases

--| How a body is read as an `a`, once the address has ended.
@[noReceiver]
def Http.Request.readsBody (a: Type) [auto codec: Json.Codec a] (request: Http.Request):
    (segments: List Text) → Http.Fit (a, List Text)
  | [_, .._] => NoFit
  | [] =>
    match Throw.toResult (() => request.json a) with
      | Ok value => Fits (value, [])
      | Err error => Refused error

--| A body that doesn't read is refused with 400.
theorem Http.Request.readsBodyRefusesBadly ∀ (a: Type) [auto codec: Json.Codec a] (request: Http.Request)
    (segments: List Text) (error: Http.ApiError)
    (refused: Http.Request.readsBody a request segments = Refused error):
    error.status = Http.Status.badRequest :=
  match segments, refused with
    | [_, .._], refused => cases
    | [], refused =>
      match read: Throw.toResult (() => request.json a), refused with
        | Ok _, refused => cases
        | Err found, refused =>
          rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused) then
            Http.Request.jsonRefusesBadly request a found read

--| A path of no segments that reads the body as an `a`. Like the query, it
--| fits only where the address has ended, so a body is never read for
--| another route's address. In a request made from the path
--| ([`Http.Request.to`]) the value is the body, as JSON, and a
--| `content-type` header says so; a link has no
--| body, so [`Http.Path.link`] shows nothing of it.
def Http.Path.ofBody (a: Type) [auto codec: Json.Codec a]: Http.Path a := {
  shape = [],
  queryHoles = [],
  bodyKind = Some (Json.shapeOf a),
  read = Http.Request.readsBody a,
  refusesBadly = Http.Request.readsBodyRefusesBadly a,
  print = value request =>
    { request |
      headers = request.headers.with (Http.Header.of "content-type" "application/json"),
      body = (Json.encodeText value).utf8
    }
}

--| How a body is read as a form's fields, once the address has ended.
def Http.Request.readsForm (request: Http.Request): (segments: List Text) → Http.Fit (List (Text, Text), List Text)
  | [_, .._] => NoFit
  | [] =>
    match Http.Form.read request.body with
      | Some fields => Fits (fields, [])
      | None => Refused Http.Form.unread

--| A body that is no form is refused with 400.
theorem Http.Request.readsFormRefusesBadly ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError)
    (refused: request.readsForm segments = Refused error):
    error.status = Http.Status.badRequest :=
  match segments, refused with
    | [_, .._], refused => cases
    | [], refused =>
      match Http.Form.read request.body, refused with
        | Some _, refused => cases
        | None, refused => rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused)

--| A path of no segments that reads the body as the fields of a form
--| ([`Http.Form`]). As [`Http.Path.ofBody`] it fits only where the address
--| has ended, and a request made from the path has the fields as its body
--| and a `content-type` header that says so.
def Http.Path.ofForm: Http.Path (List (Text, Text)) := {
  shape = [],
  queryHoles = [],
  bodyKind = Some (SMap SText SText),
  bodyIsForm = True,
  read = Http.Request.readsForm,
  refusesBadly = Http.Request.readsFormRefusesBadly,
  print = fields request =>
    { request |
      headers = request.headers.with (Http.Header.of "content-type" "application/x-www-form-urlencoded"),
      body = Http.Form.write fields
    }
}

--| A path of no segments that holds the request itself. A request made
--| from the path ([`Http.Request.to`]) takes the held request's headers
--| and body, and nothing else of it: its method and address, query
--| included, are the path's to say. With the body goes the `content-type`
--| that a `.body` hole gave it.
def Http.Path.ofRequest: Http.Path Http.Request := {
  shape = [],
  queryHoles = [],
  bodyKind = None,
  read = request segments => Fits (request, segments),
  refusesBadly = request segments error refused => cases,
  print = held request =>
    let own := request.headers.entries.filter (.name != "content-type")
    { request | headers = { entries = own ++ held.headers.entries }, body = held.body },
  hides = ["the path ends in .request, so its handler sees more of a request than a caller is told to send"]
}

--| How two paths read one after the other: the second from the segments
--| the first left.
def Http.Path.readsJoined (first: Http.Request → List Text → Http.Fit (a, List Text))
    (second: Http.Request → List Text → Http.Fit (b, List Text)) (combine: a → b → c)
    (request: Http.Request) (segments: List Text):
    Http.Fit (c, List Text) :=
  match first request segments with
    | Fits (left, rest) =>
      match second request rest with
        | Fits (right, last) => Fits (combine left right, last)
        | Refused error => Refused error
        | NoFit => NoFit
    | Refused error => Refused error
    | NoFit => NoFit

--| Two paths joined refuse only with 400 when each does.
theorem Http.Path.readsJoinedRefusesBadly ∀ (first: Http.Request → List Text → Http.Fit (a, List Text))
    (second: Http.Request → List Text → Http.Fit (b, List Text)) (combine: a → b → c)
    (firstBadly: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) (refused: first request segments
      = Refused error) => error.status = Http.Status.badRequest)
    (secondBadly: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) (refused: second request
        segments
      = Refused error) => error.status = Http.Status.badRequest)
    (request: Http.Request) (segments: List Text) (error: Http.ApiError)
    (refused: Http.Path.readsJoined first second combine request segments = Refused error):
    error.status = Http.Status.badRequest :=
  match one: first request segments, refused with
    | Fits (left, rest), refused =>
      match two: second request rest, refused with
        | Fits _, refused => cases
        | Refused found, refused =>
          rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused) then secondBadly request rest found two
        | NoFit, refused => cases
    | Refused found, refused =>
      rewrite <- Option.someInjective (Eq.cong Http.Fit.refusal refused) then firstBadly request segments found one
    | NoFit, refused => cases

--| One path then another, holding what `combine` makes of what they hold.
def Http.Path.join (first: Http.Path a) (second: Http.Path b) (combine: a → b → c) (split: c → (a, b)): Http.Path c := {
  shape = first.shape ++ second.shape,
  queryHoles = first.queryHoles ++ second.queryHoles,
  bodyKind = first.bodyKind.orElse second.bodyKind,
  bodyIsForm = if first.bodyKind.isSome then first.bodyIsForm else second.bodyIsForm,
  read = Http.Path.readsJoined first.read second.read combine,
  refusesBadly = Http.Path.readsJoinedRefusesBadly first.read second.read combine first.refusesBadly
      second.refusesBadly,
  print = value request =>
    let (left, right) := split value
    second.print right (first.print left request),
  hides = first.hides ++ second.hides
}

--| A segment read by `hole`, the path's first hole:
--| `Path.from "zones" |> .hole (Hole.nat "id")` is a `Path Nat`. A segment
--| that doesn't read is not this path's address (a 404).
def Http.FixedPath.hole (path: Http.FixedPath) (hole: Http.Hole a): Http.Path a :=
  Http.Path.join path.path (Http.Path.ofHole hole) (_ value => value) (value => ((), value))

--| A query parameter that may be absent, the path's first hole:
--| `Path.from "parcels" |> .query Status.hole` is a `Path (Option Status)`.
--| One that is there and doesn't read is a 400, `bad_query`. Of one given
--| more than once the first counts and the rest are ignored; to have them
--| all, [`Http.FixedPath.queryAll`].
def Http.FixedPath.query (path: Http.FixedPath) (hole: Http.Hole a): Http.Path (Option a) :=
  Http.Path.join path.path (Http.Path.ofQuery hole) (_ value => value) (value => ((), value))

--| A query parameter that may be given any number of times, the path's
--| first hole: `Path.from "invoices" |> .queryAll (Hole.spelled "state" State.spelling)`
--| is a `Path (List State)`, `[Sent, Draft]` for `?state=sent&state=draft` and
--| `[]` with no `state`. One that doesn't read is a 400, `bad_query`,
--| whatever the others are.
def Http.FixedPath.queryAll (path: Http.FixedPath) (hole: Http.Hole a): Http.Path (List a) :=
  Http.Path.join path.path (Http.Path.ofQueries hole) (_ value => value) (value => ((), value))

--| The request's JSON body as an `a`, the path's first hole:
--| `Path.from "quotes" |> .body Ask` is a `Path Ask`. A body that doesn't
--| read is a 400, `bad_body`, saying where. It comes last in a path: the
--| body is read only once the whole address has fitted.
def Http.FixedPath.body (path: Http.FixedPath) (a: Type) [auto codec: Json.Codec a]: Http.Path a :=
  Http.Path.join path.path (Http.Path.ofBody a) (_ value => value) (value => ((), value))

--| The body as a form's fields, names and values in order, the path's first
--| hole: `Path.from "refunds" |> .form` is a `Path (List (Text, Text))`, for
--| an API that takes no JSON ([`Http.Form`]):
--|
--|     Client.call Post payments (Path.from "refunds" |> .form)
--|       [("charge", charge), ("amount", "${pence}"), ("metadata[case]", case)] Refund
--|
--| On a server's side `fields.lookup "charge"` is the first field of that
--| name, and a body that is no form is a 400, `bad_body`. It comes last in a
--| path, as `.body` does.
def Http.FixedPath.form (path: Http.FixedPath): Http.Path (List (Text, Text)) :=
  Http.Path.join path.path Http.Path.ofForm (_ value => value) (value => ((), value))

--| The request itself, for a handler that asks for it:
--| `Path.from "echo" |> .request` is a `Path Http.Request`. Add it where
--| the route is made, not to a path that prints links.
def Http.FixedPath.request (path: Http.FixedPath): Http.Path Http.Request :=
  Http.Path.join path.path Http.Path.ofRequest (_ value => value) (value => ((), value))

--| The path with a fixed segment after it: `Paths.parcel |> .at "events"`.
def Http.Path.at (path: Http.Path a) (segment: Text) [auto whole: Http.Link.segmentFaults segment = []]: Http.Path a :=
  Http.Path.join path (Http.Path.from segment).path (value _ => value) (value => (value, ()))

--| The path with a slash at its end ([`Http.FixedPath.slash`]):
--| `Paths.parcel |> .slash` is `/parcels/7/`. Before any `.query` or
--| `.body`, as `.at` is.
def Http.Path.slash (path: Http.Path a): Http.Path a :=
  Http.Path.join path ({ segments = [""] }: Http.FixedPath).path (value _ => value) (value => (value, ()))

--| Whether the path was given a slash at its end.
def Http.Path.endsInSlash (path: Http.Path a): Bool := match path.shape.last with
  | Some (Fixed "") => True
  | _ => False

--| Whether these, which the path printed, are the segments of an address:
--| each one an address can have ([`Http.Link.isSegment`]), but for the last
--| of a path that was given a slash at its end. A hole left empty is no
--| slash.
def Http.Path.addresses (path: Http.Path a) (segments: List Text): Bool :=
  (if path.endsInSlash then segments.dropRight 1 else segments).all Http.Link.isSegment

--| The path with one more segment, read by `hole`: a `Path a` becomes a
--| `Path (a, b)`.
def Http.Path.hole (path: Http.Path a) (hole: Http.Hole b): Http.Path (a, b) :=
  Http.Path.join path (Http.Path.ofHole hole) (left right => (left, right)) (pair => pair)

--| The path with a query parameter that may be absent: a `Path a` becomes
--| a `Path (a, Option b)`.
def Http.Path.query (path: Http.Path a) (hole: Http.Hole b): Http.Path (a, Option b) :=
  Http.Path.join path (Http.Path.ofQuery hole) (left right => (left, right)) (pair => pair)

--| The path with a query parameter that may be given any number of times
--| ([`Http.FixedPath.queryAll`]): a `Path a` becomes a `Path (a, List b)`.
def Http.Path.queryAll (path: Http.Path a) (hole: Http.Hole b): Http.Path (a, List b) :=
  Http.Path.join path (Http.Path.ofQueries hole) (left right => (left, right)) (pair => pair)

--| The path with the request's JSON body as a `b`, last: a `Path a`
--| becomes a `Path (a, b)`.
def Http.Path.body (path: Http.Path a) (b: Type) [auto codec: Json.Codec b]: Http.Path (a, b) :=
  Http.Path.join path (Http.Path.ofBody b) (left right => (left, right)) (pair => pair)

--| The path with the body as a form's fields ([`Http.FixedPath.form`]),
--| last: a `Path a` becomes a `Path (a, List (Text, Text))`.
def Http.Path.form (path: Http.Path a): Http.Path (a, List (Text, Text)) :=
  Http.Path.join path Http.Path.ofForm (left right => (left, right)) (pair => pair)

--| The path with the request itself, for a handler that asks for it:
--| `Route.on Get (Paths.parcel |> .request) ((id, request) => …)`. A
--| request made from the path ([`Http.Request.to`]) leaves out the held
--| request's own query: a parameter to be sent is a `.query` hole.
def Http.Path.request (path: Http.Path a): Http.Path (a, Http.Request) :=
  Http.Path.join path Http.Path.ofRequest (left right => (left, right)) (pair => pair)

--| What the path prints into an empty request for `method`, whether or
--| not its segments are ones an address can have.
def Http.Request.printed (method: Http.Method) (path: Http.Path a) (holes: a): Http.Request :=
  path.print holes { method, path = [], query = [], headers = Http.Headers.empty, body = Bytes.empty }

--| [`Http.Request.to`] for a test, which fails when the holes hold
--| something with no address:
--| `routes.answer (Http.Test.to Get Paths.event (id, 2))`. As there, the
--| query of a request a `.request` hole holds is left out.
def Http.Test.to (method: Http.Method) (path: Http.Path a) (holes: a): {Fail} Http.Request :=
  (Http.Request.to method path holes).orFail "what the holes hold has no address: ${Http.Path.link path holes}"

--| The address the path stands for, given what its holes hold:
--| `Paths.event.link (ParcelId 7, 2)` is `/parcels/7/events/2`. Each piece
--| is percent-encoded ([`Http.Link.encode`]). A text hole of a segment that
--| holds the empty text, `.` or `..` has no address, and the link written for it is
--| one a server refuses or takes for another address; where the text
--| comes from outside, ask [`Http.Path.address`].
def Http.Path.link (path: Http.Path a) (holes: a): Text :=
  let request := Http.Request.printed Get path holes
  Http.Link.text { segments = request.path, query = request.query }

--| [`Http.Path.link`], or `None` when what the holes hold has no address:
--| a segment would be the empty text, `.` or `..`
--| ([`Http.Link.isSegment`]).
def Http.Path.address (path: Http.Path a) (holes: a): Option Text :=
  (Http.Request.to Get path holes).map (request => Http.Link.text { segments = request.path, query = request.query })

--| The request for `method` at the path, given what its holes hold. On a
--| path with no `.request`, it is the request the path reads `holes` back
--| from, so one that a route on the path answers. Its address is
--| [`Http.Path.address`]'s, its body what a `.body` hole holds, as JSON,
--| and it has no headers.
--|
--| A `.request` hole gives it the held request's headers and body, the
--| body in place of a `.body` hole's. The held request's method, path and
--| query are left out, so what such a hole reads back is the request made
--| and not the one held: a query parameter to be sent is a `.query` hole.
--|
--|   Http.Request.to Get Paths.event (ParcelId 7, 2)       -- GET /parcels/7/events/2
--|   Http.Request.to Post Paths.quotes ask                 -- POST /quotes, with `ask` as its body
--|
--| `None` when what the holes hold has no address, as for `address`. The
--| holes may hold values known only when the program runs, which
--| [`Http.Test.get`]'s literal address can't; in a test,
--| [`Http.Test.to`].
def Http.Request.to (method: Http.Method) (path: Http.Path a) (holes: a): Option Http.Request :=
  let request := Http.Request.printed method path holes
  if path.addresses request.path then Some request else None

--| What the path reads from this address, if the address is its own and
--| one a server reads ([`Http.Target.read`]): for a test that a link reads
--| back.
def Http.Path.parse (path: Http.Path a) (target: Text): Option a :=
  match Throw.toOption (() => Http.Target.read target.utf8) with
    | Some (segments, query) =>
      path.read { method = Get, path = segments, query, headers = Http.Headers.empty, body = Bytes.empty } segments
        |> match some
          | Fits (value, []) => value
    | None => None

--| One of the answers a route is known to give, for a description of the
--| service: its status, and the shape of its JSON body, or `None` for no
--| body.
type Http.Route.Answer = { status: Http.Status, shape: Option Described.Shape }

--| One route: a method, an address, and the handler for a request that
--| fits. A handler may refuse (`Throw Http.ApiError`) and fail (`Fail`);
--| `e` is whatever else it performs.
type Http.Route (e: Effect.Effects) = {
  method: Http.Method,
  shape: List Http.Segment,
  query: List Http.QueryHole,
  body: Option Described.Shape,
  -- Whether that body is a form's fields and not JSON.
  bodyIsForm: Bool := False,
  -- The content type of its 200, for a description of the service ([`Http.Route.answers`]).
  contentType: Option Text := None,
  -- Whether that 200 is bytes and not text ([`Http.Route.answersBytes`]).
  answersInBytes: Bool := False,
  -- The answers with JSON in them, or nothing, that a route made from an [`Http.Endpoint`] knows it gives.
  answersWith: List Http.Route.Answer := [],
  run: Http.Request → Http.Fit (() → {Throw Http.ApiError, Fail | e} Http.Response)
}

--| What [`Http.Route.on`] and [`Http.Route.serving`] make, so that a law
--| about routes, such as [`Http.Route.handles`], is about both: the route for
--| `method` at `path`, answered by `handler`, with what it says of its answers
--| to a description of the service.
def Http.Route.described (method: Http.Method) (path: Http.Path a)
    (handler: a → {Throw Http.ApiError, Fail | e} Http.Response) (answersWith: List Http.Route.Answer):
    Http.Route e :=
  {
    method,
    shape = path.shape,
    query = path.queryHoles,
    body = path.bodyKind,
    bodyIsForm = path.bodyIsForm,
    run = request =>
      match path.read request request.path with
        | Fits (value, []) => Fits (() => handler value)
        | Fits _ => NoFit
        | Refused error => Refused error
        | NoFit => NoFit,
    answersWith
  }

--| The route for `method` at `path`, answered by `handler`, which takes
--| what the path's holes hold: `Route.on Get Paths.zone (id => …)`,
--| `Route.on Get Paths.event ((id, seq) => …)`.
def Http.Route.on (method: Http.Method)
    (path: Http.Path a) (handler: a → {Throw Http.ApiError, Fail | e} Http.Response):
    Http.Route e :=
  Http.Route.described method path handler []

--| The route for `method` at a path with no holes:
--| `Route.fixed Get (Path.from "health") (() => Http.ok "up")`.
def Http.Route.fixed (method: Http.Method)
    (path: Http.FixedPath) (handler: () → {Throw Http.ApiError, Fail | e} Http.Response):
    Http.Route e :=
  Http.Route.on method path.path handler

--| The route, saying to a description of the service
--| ([`Http.OpenApi.document`]) that what it answers with 200 is text of
--| this content type:
--| `Route.on Get Paths.export exported |> .answers "text/csv; charset=utf-8"`.
--| For a route whose handler ends in [`Http.okText`]. It is the program's
--| word: the answer's own header is what the handler gives it.
def Http.Route.answers (route: Http.Route e) (contentType: Text): Http.Route e :=
  { route | contentType = Some contentType, answersInBytes = False }

--| The route, saying to a description of the service that what it answers
--| with 200 is bytes of this content type, not text:
--| `Route.on Get Paths.invoice invoice |> .answersBytes "application/pdf"`.
--| For a route whose handler ends in [`Http.okBytes`]; the program's word,
--| as with [`Http.Route.answers`].
def Http.Route.answersBytes (route: Http.Route e) (contentType: Text): Http.Route e :=
  { route | contentType = Some contentType, answersInBytes = True }

--| The route's address as a listing writes it: `/parcels/{id: ParcelId}`.
def Http.Route.address (route: Http.Route e): Text := "/" ++ (route.shape.map Http.Segment.shown |> Text.join '/')

--| The route in one line: its method, its address, then its query
--| parameters and its body, `POST /parcels/{id: ParcelId} ?notify: Text body: Event`.
--| A form's body is `body: form`.
def Http.Route.line (route: Http.Route e): Text :=
  Text.joinWith
    ([route.method.name, route.address]
      ++ route.query.map (hole => "?${hole.name}: ${hole.kind}")
      ++ (route.body.map (shape => "body: ${if route.bodyIsForm then "form" else Http.Hole.bodyKind shape}")).toList)
    " "

--| A service's routes, in the order they are tried. Every handler may
--| refuse and fail, and a service whose handlers do nothing else leaves
--| `e` open: `def routes: Http.Routes e := […]`. A row can't be written
--| in `e`'s place (`Http.Routes {IO}` isn't a type), so a named list's
--| handlers perform nothing of their own: handlers that print, or perform
--| an ability of the program's, are written as a function from the
--| request and served by `Http.serveWith`.
type Http.Routes (e: Effect.Effects) = List (Http.Route e)

--| Every route in one line each ([`Http.Route.line`]): what a service
--| prints as its listing.
def Http.Routes.describe (routes: Http.Routes e): List Text := routes.map Http.Route.line

--| The route under a fixed first segment ([`Http.Routes.under`]): it
--| reads the request with that segment taken off its address.
def Http.Route.under (route: Http.Route e) (prefix: Text): Http.Route e := { route |
  shape = [Fixed prefix, ..route.shape],
  run = request =>
    match request.path with
      | [first, ..rest] => if first == prefix then route.run { request | path = rest } else NoFit
      | [] => NoFit
}

--| The routes under a fixed first segment: `adminRoutes.under "admin"`.
def Http.Routes.under (routes: Http.Routes e) (prefix: Text): Http.Routes e := routes.map (.under prefix)

--| What a list of routes makes of a request.
type Http.Found (e: Effect.Effects) =
  | Handler (run: () → {Throw Http.ApiError, Fail | e} Http.Response)
  | BadRequest (error: Http.ApiError)
  | WrongMethod (allowed: List Http.Method)
  | NoSuchPath

--| The methods without repeats, in order of first appearance.
def Http.Routes.distinct (methods: List Http.Method): List Http.Method :=
  methods.foldLeft [] (seen method => if seen.any (.name == method.name) then seen else seen ++ [method])

--| The methods a client may use where routes take `methods`: those, and
--| `HEAD` after `GET`, which a `Get` route answers too.
def Http.Routes.withHead (methods: List Http.Method): List Http.Method :=
  Http.Routes.distinct
    (methods.flatMap (match
      | Get => [Get, Http.Method.Head]
      | method => [method]))

--| Of `onPath`, routes whose addresses all fit a request, the one that
--| takes `method`: the first with that method, or for `Head` with none,
--| the first `Get` route.
def Http.Routes.taking (onPath: List (Http.Route e)) (method: Http.Method): Option (Http.Route e) :=
  let takes := (wanted: Http.Method) => List.find onPath (.method.name == wanted.name)
  match (takes method, method) with
    | (None, Http.Method.Head) => takes Get
    | (found, _) => found

--| The route that answers `request`, in one line as the listing has it
--| but for its method, which is the request's: `HEAD /zones/{id: Nat}`.
--| `None` when no route takes the request. The service's own words for a
--| request: nothing of the client's text is in it.
def Http.Routes.lineFor (routes: Http.Routes e) (request: Http.Request): Option Text :=
  (Http.Routes.taking (routes.filter (route => (route.run request).onPath)) request.method).map (route =>
    "${route.method.name} ${route.address}")

--| The first route whose method and address fit. When only addresses fit,
--| the methods of the routes they belong to: a 405 must list them
--| (RFC 9110 §15.5.6).
--|
--| A `HEAD` with no `Head` route at its address goes to the first `Get`
--| route there, since `HEAD` is `GET` without the content (RFC 9110
--| §9.3.2). The handler runs as for a `GET` and sees the request as it was
--| sent, method `Head`; its response keeps its body, from which
--| [`Http.Response.toBytes`] counts `content-length` and then leaves the
--| body out. A `Head` route, wherever it is in the list, is tried first.
def Http.Routes.find (routes: Http.Routes e) (request: Http.Request): Http.Found e :=
  let onPath := routes.filter (route => (route.run request).onPath)
  match Http.Routes.taking onPath request.method with
    | Some route =>
      match route.run request with
        | Fits run => Handler run
        | Refused error => BadRequest error
        | NoFit => NoSuchPath
    | None => if onPath.isEmpty then NoSuchPath else WrongMethod (Http.Routes.withHead (onPath.map (.method)))

--| The methods the routes take at this request's address: what a 405's
--| `allow` lists. `HEAD` is among them wherever `GET` is.
def Http.Routes.allowed (routes: Http.Routes e) (request: Http.Request): List Http.Method :=
  Http.Routes.withHead (routes.filter (route => (route.run request).onPath) |> .map (.method))

--| A route that can never answer, and the earlier route that takes every
--| request it would: both as [`Http.Route.line`] writes them.
type Http.Routes.Hidden = { route: Text, hiddenBy: Text }

--| Whether every address the route `later` takes, `route` takes first:
--| the same method, and each segment covered ([`Http.Segment.covers`]).
--| A `Get` route doesn't hide a `Head` route, which is tried first for a
--| `HEAD` wherever it stands.
def Http.Route.hides (route later: Http.Route e): Bool :=
  route.method.name == later.method.name
    ∧ route.shape.length == later.shape.length
    ∧ (route.shape.zip later.shape).all (pair => pair.fst.covers pair.snd)

--| The routes that can never answer, each with the earlier route that
--| hides it, judged from the routes' shapes: `/users/me` after
--| `/users/{user: Text}` is hidden; `/parcels/new` after
--| `/parcels/{id: Nat}` isn't, since `new` isn't a number. Two holes of
--| different kinds are taken not to hide each other unless the first reads
--| any text, so a hidden route can be missed, never wrongly reported.
def Http.Routes.hidden: (routes: Http.Routes e) → List Http.Routes.Hidden
  | [] => []
  | [first, ..rest] =>
    (rest.filter (later => first.hides later) |> .map (later => { route = later.line, hiddenBy = first.line }))
      ++ Http.Routes.hidden rest

--| The refusal for an address no route has: 404, `no_such_route`.
def Http.Routes.notFound: Http.ApiError :=
  { status = Http.Status.notFound, code = "no_such_route", message = "nothing here", details = JObject [] }

--| The refusal for an address whose routes take only `allowed`: 405,
--| `method_not_allowed`, with the methods in the `allow` header
--| (RFC 9110 §15.5.6) and in `details.allow`.
def Http.Routes.notAllowed (allowed: List Http.Method): Http.ApiError :=
  let names := allowed.map (.name)
  {
    status = Http.Status.methodNotAllowed,
    code = "method_not_allowed",
    message = "this address takes ${Text.joinWith names ", "}",
    details = JObject [("allow", JList (names.map JText))],
    headers = (Http.Header.parse "allow" (Text.joinWith names ", ")).toList
  }

--| The routes as the function a server runs and [`Http.answer`] takes:
--| `Http.answer routes.respond request`. The first route that fits
--| answers. Otherwise it throws: [`Http.Routes.notFound`] for an address no
--| route has, [`Http.Routes.notAllowed`] when routes have the address but
--| not the method, and a 400 (`bad_query`, `bad_body`) when the route's
--| query or body doesn't read.
--|
--| A list in which a route can never answer is refused when compiled: the
--| message shows [`Http.Routes.hidden`]'s finding, the route and the one
--| hiding it. For a list made at run time, [`Http.Routes.respondUnchecked`].
def Http.Routes.respond (routes: Http.Routes e)
    [auto reachable: Http.Routes.hidden routes = []] (request: Http.Request):
    {Throw Http.ApiError, Fail | e} Http.Response :=
  Http.Routes.respondUnchecked routes request

--| One request to its answer by these routes, as [`Http.serve`] answers
--| it: [`Http.answer`] of [`Http.Routes.respond`], with the same check
--| when compiled that every route can answer. What a test of a service
--| calls: `routes.answer (Http.Test.get "/zones/2")`.
def Http.Routes.answer (routes: Http.Routes e)
    [auto reachable: Http.Routes.hidden routes = []] (request: Http.Request):
    {e} Http.Response :=
  Http.answer (Http.Routes.respondUnchecked routes) request

--| [`Http.Routes.respond`] without the check that every route can answer.
def Http.Routes.respondUnchecked (routes: Http.Routes e) (request: Http.Request):
    {Throw Http.ApiError, Fail | e} Http.Response :=
  match Http.Routes.find routes request with
    | Handler run => run ()
    | BadRequest error => Throw.throw error
    | WrongMethod allowed => Throw.throw (Http.Routes.notAllowed allowed)
    | NoSuchPath => Throw.throw Http.Routes.notFound

--| A number hole reads back what it shows.
theorem Http.Hole.natReadShow ∀ (name: Text) (n: Nat):
    (Http.Hole.nat name).read ((Http.Hole.nat name).show n) = Some n :=
  calc n.toText.toNat.flatMap (number => if number.toText == n.toText then Some number else None)
    _ = (Some n).flatMap (number => if number.toText == n.toText then Some number else None) :=
      Eq.cong
        (read => Option.flatMap read (number => if number.toText == n.toText then Some number else None))
        (Text.toNatToText n)
    _ = Some n := Eq.cong (same => if same then Some n else None) (DecEq.refl n.toText)

--| Every number can be a segment of an address.
theorem Http.Hole.natIsSegment ∀ (n: Nat): Http.Link.isSegment n.toText = True :=
  rewrite Nat.toTextNot n "" byComputing, Nat.toTextNot n "." byComputing, Nat.toTextNot n ".." byComputing

--| A boolean hole reads back what it shows.
theorem Http.Hole.boolReadShow ∀ (name: Text) (value: Bool):
    (Http.Hole.bool name).read ((Http.Hole.bool name).show value) = Some value :=
  match value with | True | False => byComputing

--| A day hole reads back what it shows, for a day of the years 1 to 9999.
theorem Http.Hole.dateReadShow ∀ (name: Text) (date: Date)
    (inRange: 1 ≤ date.year ∧ date.year ≤ 9999):
    (Http.Hole.date name).read ((Http.Hole.date name).show date) = Some date :=
  Date.readText date inRange

--| A moment hole reads back what it shows, for a moment of the years 1 to
--| 9999 in UTC.
theorem Http.Hole.instantReadShow ∀ (name: Text) (instant: Instant)
    (inRange: 1 ≤ instant.date.year ∧ instant.date.year ≤ 9999):
    (Http.Hole.instant name).read ((Http.Hole.instant name).show instant) = Some instant :=
  calc (Instant.read instant.text).flatMap (found => if found.text == instant.text then Some found else None)
    _ = (Some instant).flatMap (found => if found.text == instant.text then Some found else None) :=
      Eq.cong
        (read => Option.flatMap read (found => if found.text == instant.text then Some found else None))
        (Instant.readText instant inRange)
    _ = Some instant := Eq.cong (same => if same then Some instant else None) (DecEq.refl instant.text)

--| A text hole reads back what it shows, when that can be a segment: the
--| empty text, `.` and `..` have no address to be read back from.
theorem Http.Hole.textReadShow ∀ (name text: Text)
    (segment: Http.Link.isSegment text = True):
    (Http.Hole.text name).read ((Http.Hole.text name).show text) = Some text :=
  Eq.cong (fine => if fine then Some text else None) segment

--| As a query parameter, a text hole reads back whatever it shows, the
--| empty text included.
theorem Http.Hole.textQueryReadShow ∀ (name text: Text):
    (Http.Hole.text name).readQuery ((Http.Hole.text name).show text) = Some text :=
  byComputing

--| A hole of words reads back what it shows, as a segment and as a query
--| parameter, whatever the value.
theorem Http.Hole.spelledReadShow ∀ (name: Text) (spelling: Spelling a)
    [auto segments: Http.Hole.wordFaults spelling = []] (value: a):
    let hole := Http.Hole.spelled name spelling
    (hole.read (hole.show value) = Some value) ∧ (hole.readQuery (hole.show value) = Some value) :=
  Both (spelling.readWord value) (spelling.readWord value)

--| A hole of words that may grow reads back what it shows, as a query
--| parameter, and as a segment if the word can be one, whatever the value is
--| but one that holds a known word in the other constructor: `reads` is
--| [`Spelling.Open.readBack`] for a value that was read from a text, and
--| [`Spelling.Open.readBackKnown`] for a known one.
theorem Http.Hole.openSpelledReadShow ∀ (name: Text) (spelling: Spelling.Open a) (value: a)
    (reads: spelling.read (spelling.word value) = value):
    let hole := Http.Hole.openSpelled name spelling
    (hole.readQuery (hole.show value) = Some value)
      ∧ (Http.Link.isSegment (spelling.word value) = True → hole.read (hole.show value) = Some value) :=
  Both (Eq.cong Some reads) (segment => rewrite segment, reads)

--| A wrapped hole reads back what it shows, when the hole under it does
--| and `unwrap` undoes `wrap`.
theorem Http.Hole.asReadShow ∀ (hole: Http.Hole a) (kind: Text) (wrap: a → b) (unwrap: b → a) (value: b)
    (under: hole.read (hole.show (unwrap value)) = Some (unwrap value))
    (undone: wrap (unwrap value) = value):
    (hole.as kind wrap unwrap).read ((hole.as kind wrap unwrap).show value) = Some value :=
  calc (hole.read (hole.show (unwrap value))).map wrap
    _ = (Some (unwrap value)).map wrap := Eq.cong (read => Option.map read wrap) under
    _ = Some value := Eq.cong Some undone

--| Of a list of values, each of which the hole reads back from what it
--| shows, all are read back, in order.
theorem Http.Hole.readEachShown ∀ (hole: Http.Hole a)
    (each: ∀ (value: a) => hole.readQuery (hole.show value) = Some value) (values: List a):
    hole.readEach (values.map hole.show) = Ok values :=
  match values with
    | [] => byComputing
    | [value, ..rest] => rewrite each value, Http.Hole.readEachShown hole each rest

--| [`Http.Hole.asReadShow`] for a query parameter.
theorem Http.Hole.asQueryReadShow ∀ (hole: Http.Hole a) (kind: Text) (wrap: a → b) (unwrap: b → a) (value: b)
    (under: hole.readQuery (hole.show (unwrap value)) = Some (unwrap value))
    (undone: wrap (unwrap value) = value):
    (hole.as kind wrap unwrap).readQuery ((hole.as kind wrap unwrap).show value) = Some value :=
  calc (hole.readQuery (hole.show (unwrap value))).map wrap
    _ = (Some (unwrap value)).map wrap := Eq.cong (read => Option.map read wrap) under
    _ = Some value := Eq.cong Some undone

type Http.Tests.ParcelId = { value: Nat }

def Http.Tests.parcel (value: Nat): Http.Tests.ParcelId := { value }

type Http.Tests.Stage = | Booked | Delivered

def Http.Tests.Stage.name: (stage: Http.Tests.Stage) → Text
  | Http.Tests.Stage.Booked => "booked"
  | Http.Tests.Stage.Delivered => "delivered"

def Http.Tests.Stage.read: (text: Text) → Option Http.Tests.Stage := match some
  | "booked" => Http.Tests.Stage.Booked
  | "delivered" => Http.Tests.Stage.Delivered

def Http.Tests.parcelId: Http.Hole Http.Tests.ParcelId := (Http.Hole.nat "id").as "ParcelId" Http.Tests.parcel (.value)

def Http.Tests.stage: Http.Hole Http.Tests.Stage :=
  (Http.Hole.text "status").refine "Stage" Http.Tests.Stage.read Http.Tests.Stage.name

def Http.Tests.Paths.parcels: Http.FixedPath := Http.Path.from "parcels"

def Http.Tests.Paths.search: Http.Path (Option Http.Tests.Stage) := Http.Tests.Paths.parcels |> .query Http.Tests.stage

def Http.Tests.Paths.blank: Http.FixedPath := Http.Tests.Paths.parcels |> .at "new"

def Http.Tests.Paths.parcel: Http.Path Http.Tests.ParcelId := Http.Tests.Paths.parcels |> .hole Http.Tests.parcelId

def Http.Tests.Paths.event: Http.Path (Http.Tests.ParcelId, Nat) :=
  Http.Tests.Paths.parcel |> .at "events" |> .hole (Http.Hole.nat "seq")

def Http.Tests.Paths.parcelsOf: Http.Path Text :=
  Http.Path.from "users" |> .hole (Http.Hole.text "user") |> .at "parcels"

def Http.Tests.Paths.refund: Http.Path Http.Tests.ParcelId := Http.Tests.Paths.parcel |> .at "refund"

def Http.Tests.admin: Http.Routes e := [
  Http.Route.on Get (Http.Tests.Paths.parcelsOf |> .request) ((user, request) =>
    Http.ok "${(request.headers.get "x-user").getOrElse "nobody"} reads ${user}'s parcels"),
  Http.Route.on Post Http.Tests.Paths.refund (id => Http.ok "refunds ${id.value}")
]

def Http.Tests.toolRoutes: Http.Routes e := [
  Http.Route.on Get (Http.Path.from "tools" |> .query (Http.Hole.bool "available")) (wanted =>
    Http.ok (wanted.map Bool.not))
]

def Http.Tests.parcelRoutes: Http.Routes e := [
  Http.Route.on Post (Http.Path.from "quotes" |> .body Http.Tests.Ask) (ask => Http.ok "quote ${ask.grams.toNat}"),
  Http.Route.on Post (Http.Tests.Paths.parcels |> .body Http.Tests.Ask) (ask =>
    Http.created "booked to ${ask.postcode}"),
  Http.Route.on Get Http.Tests.Paths.search (stage =>
    Http.ok "list ${(stage.map Http.Tests.Stage.name).getOrElse "all"}"),
  Http.Route.fixed Get Http.Tests.Paths.blank (() => Http.ok "a blank form"),
  Http.Route.on Get Http.Tests.Paths.parcel (id => Http.ok "parcel ${id.value}"),
  Http.Route.on Get Http.Tests.Paths.event ((id, seq) => Http.ok "parcel ${id.value} event ${seq}"),
  Http.Route.on Http.Method.Delete Http.Tests.Paths.parcel (_ => Http.noContent),
  ..Http.Tests.admin.under "admin"
]

--| A `Head` route after the `Get` route for the same address, and an
--| address only `Post` takes. The handlers say which method they saw.
def Http.Tests.heads: Http.Routes e := [
  Http.Route.on Get (Http.Tests.Paths.parcel |> .request) ((id, request) =>
    (Http.ok "parcel ${id.value} by ${request.method.name}").withHeader "cache-control" "no-store"),
  Http.Route.fixed Get Http.Tests.Paths.blank (() => Http.ok "a blank form"),
  Http.Route.fixed Http.Method.Head Http.Tests.Paths.blank (() => Http.noContent),
  Http.Route.on Post Http.Tests.Paths.refund (id => Http.ok "refunds ${id.value}")
]

--| A hole that reads any text, put before a fixed segment, hides it.
def Http.Tests.hiding: Http.Routes e := [
  Http.Route.on Get (Http.Path.from "users" |> .hole (Http.Hole.text "user")) (user => Http.ok user),
  Http.Route.fixed Get (Http.Path.from "users" |> .at "me") (() => Http.ok "me")
]

def Http.Tests.told (request: Http.Request): (Nat, Text) :=
  let response := Http.answer Http.Tests.parcelRoutes.respond request
  (response.status.code, Http.Tests.bodyText response)

def Http.Tests.refusal (code message: Text): Text := "{\"code\":\"${code}\",\"message\":\"${message}\"}"

test "Routes: the routes, listed" :=
  Http.Tests.parcelRoutes.describe
    == ["POST /quotes body: Ask", "POST /parcels body: Ask", "GET /parcels ?status: Stage", "GET /parcels/new",
      "GET /parcels/{id: ParcelId}", "GET /parcels/{id: ParcelId}/events/{seq: Nat}", "DELETE /parcels/{id: ParcelId}",
      "GET /admin/users/{user: Text}/parcels", "POST /admin/parcels/{id: ParcelId}/refund"]
test "Routes: eleven requests" :=
  [
        Http.Test.post "/parcels" ({ postcode = "EH1 1AA", grams = 1200 }: Http.Tests.Ask),
        Http.Test.postText "/parcels" "a heavy one",
        Http.Test.get "/parcels?status=booked",
        Http.Test.get "/parcels?status=lost",
        Http.Test.get "/parcels/new",
        Http.Test.get "/parcels/7",
        Http.Test.get "/parcels/7/events/2",
        Http.Test.get "/parcels/seven",
        Http.Test.postText "/parcels/7" "not a booking",
        Http.Test.get "/admin/users/grace/parcels",
        (Http.Test.get "/admin/users/grace/parcels").withHeader "x-user" "ada"
      ].map Http.Tests.told
    == [
      (201, "\"booked to EH1 1AA\""),
      (400, Http.Tests.refusal "bad_body" "line 1, column 1: expected a value, found 'a'"),
      (200, "\"list booked\""),
      (400, Http.Tests.refusal "bad_query" "status: expected a Stage, got 'lost'"),
      (200, "\"a blank form\""),
      (200, "\"parcel 7\""),
      (200, "\"parcel 7 event 2\""),
      (404, Http.Tests.refusal "no_such_route" "nothing here"),
      (
        405,
        "{\"code\":\"method_not_allowed\",\"message\":\"this address takes GET, HEAD, DELETE\",\"details\":{\"allow\":[\"GET\",\"HEAD\",\"DELETE\"]}}"
      ),
      (200, "\"nobody reads grace's parcels\""),
      (200, "\"ada reads grace's parcels\"")
    ]
test "Routes: a 405 says what the address takes, in allow" :=
  (Http.answer Http.Tests.parcelRoutes.respond (Http.Test.postText "/parcels/7" "")).headers.get "allow"
    == Some "GET, HEAD, DELETE"
test "Routes: allow lists each method once, and only those of the address" :=
  [Http.Test.get "/quotes", Http.Test.get "/parcels/7", Http.Test.get "/nowhere"].map (request =>
    (Http.Tests.parcelRoutes.allowed request).map (.name))
    == [["POST"], ["GET", "HEAD", "DELETE"], []]
test "Routes: links are printed from the same values" :=
  [
    Http.Tests.Paths.event.link (Http.Tests.parcel 7, 2),
    Http.Tests.Paths.search.link (Some Http.Tests.Stage.Booked),
    Http.Tests.Paths.search.link None,
    Http.Tests.Paths.blank.link,
    Http.Tests.Paths.parcelsOf.link "ada lovelace/é&co"
  ]
    == ["/parcels/7/events/2", "/parcels?status=booked", "/parcels", "/parcels/new",
      "/users/ada%20lovelace%2F%C3%A9&co/parcels"]
test "Routes: a link reads back through its own path" :=
  Http.Tests.Paths.event.parse (Http.Tests.Paths.event.link (Http.Tests.parcel 7, 2)) == Some (Http.Tests.parcel 7, 2)
    ∧ Http.Tests.Paths.search.parse (Http.Tests.Paths.search.link (Some Http.Tests.Stage.Delivered))
      == Some (Some Http.Tests.Stage.Delivered)
    ∧ Http.Tests.Paths.event.parse "/parcels/7/events" == None
    ∧ Http.Tests.Paths.parcelsOf.parse (Http.Tests.Paths.parcelsOf.link "ada lovelace/é&co") == Some "ada lovelace/é&co"
test "Routes: an address has one spelling, so a slash at the end is another address" :=
  [Http.Test.get "/parcels/new", Http.Test.get "/parcels/new/", Http.Test.get "/parcels", Http.Test.get "/parcels/"].map
    (request => (Http.answer Http.Tests.parcelRoutes.respond request).status.code)
    == [200, 404, 200, 404]
    ∧ [Http.Test.get "/users/ada", Http.Test.get "/users/"].map (request =>
      (Http.answer Http.Tests.hiding.respondUnchecked request).status.code)
      == [200, 404]
    ∧ ["/parcels//new", "//parcels", "/parcels/./new", "/parcels/../parcels", "/p%61rcels", "/parcels/7%2E5"].map
      (target => (Http.Target.served target, Http.Tests.Paths.blank.path.parse target))
      == List.replicate 6 (False, None)
test "Routes: a number in an address has one spelling, so a zero in front is another address" :=
  [Http.Test.get "/parcels/7", Http.Test.get "/parcels/07", Http.Test.get "/parcels/0", Http.Test.get "/parcels/00"].map
    (request => (Http.answer Http.Tests.parcelRoutes.respond request).status.code)
    == [200, 404, 200, 404]
    ∧ ["/parcels/7/events/3", "/parcels/7/events/03", "/parcels/07/events/3"].map Http.Tests.Paths.event.parse
      == [Some (Http.Tests.parcel 7, 3), None, None]
    ∧ ["7", "07", "0", "00", "", "७"].map Http.Hole.readNat == [Some 7, None, Some 0, None, None, None]

test "Routes: a boolean hole takes true and false and nothing else, and a route says which it wants" :=
  [
    Http.Test.get "/tools?available=true",
    Http.Test.get "/tools?available=false",
    Http.Test.get "/tools",
    Http.Test.get "/tools?available=True",
    Http.Test.get "/tools?available=1",
    Http.Test.get "/tools?available="
  ].map
    (request =>
      let response := Http.answer Http.Tests.toolRoutes.respond request
      (response.status.code, response.body.toText.getOrElse "not UTF-8"))
    == [
      (200, "false"),
      (200, "true"),
      (200, "null"),
      (400, Http.Tests.refusal "bad_query" "available: expected true or false, got 'True'"),
      (400, Http.Tests.refusal "bad_query" "available: expected true or false, got '1'"),
      (400, Http.Tests.refusal "bad_query" "available: expected true or false, got ''")
    ]
    ∧ Http.Tests.toolRoutes.describe == ["GET /tools ?available: Bool"]
    ∧ ["true", "false", "TRUE", " true", ""].map (Http.Hole.bool "b").read == [Some True, Some False, None, None, None]

def Http.Tests.rota: Http.Path (Date, Option Instant) :=
  Http.Path.from "rota" |> .hole (Http.Hole.date "day") |> .query (Http.Hole.instant "from")

def Http.Tests.rotaRoutes: Http.Routes e := [
  Http.Route.on Get Http.Tests.rota ((day, from) =>
    Http.ok "${day.addDays 1} ${(from.map (.text)).getOrElse "all day"}")
]

test "Routes: ?q= is the empty text, ?q too, and no q is none; each is written as it reads back" :=
  let search := Http.Path.from "books" |> .query (Http.Hole.text "q")
  let named := Http.Path.from "books" |> .query ((Http.Hole.text "q").as "Title" (text => Some text) (.getOr ""))
  ["/books", "/books?q=", "/books?q", "/books?q=.", "/books?q=..", "/books?q=a%20b"].map search.parse
    == [Some None, Some (Some ""), Some (Some ""), Some (Some "."), Some (Some ".."), Some (Some "a b")]
    ∧ [None, Some "", Some ".", Some "a&b="].map search.link
      == ["/books", "/books?q=", "/books?q=.", "/books?q=a%26b%3D"]
    ∧ [None, Some "", Some ".", Some "..", Some "a&b="].all (given => search.parse (search.link given) == Some given)
    ∧ (search.address (Some ""), named.parse "/books?q=") == (Some "/books?q=", Some (Some (Some "")))
def Http.Tests.numberedRoutes: Http.Routes e := [
  Http.Route.on Get (Http.Path.from "zones" |> .query (Http.Hole.nat "n")) (_ => Http.noContent),
  Http.Route.on Get Http.Tests.Paths.search (_ => Http.noContent)
]

test "Routes: ?n= is still a 400 for a number, and ?status= for a type of some texts only" :=
  ["n: expected a whole number, got ''", "status: expected a Stage, got ''"].map (why =>
    (400, Http.Tests.refusal "bad_query" why))
    == [
      Http.Tests.numberedRoutes.answer (Http.Test.get "/zones?n="),
      Http.Tests.numberedRoutes.answer (Http.Test.get "/parcels?status=")
    ].map
      (response => (response.status.code, Http.Tests.bodyText response))
test "Routes: a day in an address and a moment in a query, and what is neither" :=
  let refused := (given: Text) =>
    (
      400,
      Http.Tests.refusal "bad_query"
        "from: expected a moment in UTC such as 2026-12-24T14:08:01Z, with a fraction only if it isn't 0 (.500 or .000250), got '${given}'"
    )
  let nowhere := (404, Http.Tests.refusal "no_such_route" "nothing here")
  [
    Http.Test.get "/rota/2026-12-31",
    Http.Test.get "/rota/2026-12-31?from=2026-12-31T09:30:00Z",
    Http.Test.get "/rota/2026-12-31?from=2026-12-31T09%3A30%3A00.500Z",
    Http.Test.get "/rota/2026-02-30",
    Http.Test.get "/rota/2026-2-3",
    Http.Test.get "/rota/today",
    Http.Test.get "/rota/2026-12-31?from=noon",
    Http.Test.get "/rota/2026-12-31?from=2026-12-31T09:30:00",
    Http.Test.get "/rota/2026-12-31?from=2026-12-31T10:30:00%2B01:00",
    Http.Test.get "/rota/2026-12-31?from=2026-12-31T09:30:00.000Z"
  ].map
    (request =>
      let response := Http.Tests.rotaRoutes.answer request
      (response.status.code, Http.Tests.bodyText response))
    == [
      (200, "\"2027-01-01 all day\""),
      (200, "\"2027-01-01 2026-12-31T09:30:00Z\""),
      (200, "\"2027-01-01 2026-12-31T09:30:00.500Z\""),
      nowhere,
      nowhere,
      nowhere,
      refused "noon",
      refused "2026-12-31T09:30:00",
      refused "2026-12-31T10:30:00+01:00",
      refused "2026-12-31T09:30:00.000Z"
    ]
    ∧ Http.Tests.rotaRoutes.describe == ["GET /rota/{day: Date} ?from: Instant"]

test "Routes: a link with a day and a moment reads back" :=
  let holes := (Date.of 2026 12 31, Some (Instant.at (Date.of 2026 12 31) 9 30 0 (microsecond := 250)))
  Http.Tests.rota.link holes == "/rota/2026-12-31?from=2026-12-31T09%3A30%3A00.000250Z"
    ∧ Http.Tests.rota.parse (Http.Tests.rota.link holes) == Some holes
    ∧ (Http.Tests.rotaRoutes.answer (Http.Test.to Get Http.Tests.rota holes)).status.code == 200

test "Routes: a text hole holding nothing, . or .. has no address" :=
  ["", ".", "..", "...", "a.b"].map (user =>
    (Http.Tests.Paths.parcelsOf.link user, Http.Tests.Paths.parcelsOf.address user))
    == [
      ("/users//parcels", None),
      ("/users/./parcels", None),
      ("/users/../parcels", None),
      ("/users/.../parcels", Some "/users/.../parcels"),
      ("/users/a.b/parcels", Some "/users/a.b/parcels")
    ]
    ∧ ["", ".", ".."].map (user => Http.Tests.Paths.parcelsOf.parse (Http.Tests.Paths.parcelsOf.link user))
      == [None, None, None]
test "Routes: a request made from a path is answered by the route on it, holes known only at run time" :=
  [7, 8].map (id => (Http.Request.to Get Http.Tests.Paths.event (Http.Tests.parcel id, 2)).map Http.Tests.told)
    == [Some (200, "\"parcel 7 event 2\""), Some (200, "\"parcel 8 event 2\"")]
test "Routes: a request made from a path carries its query and its body" :=
  let ask: Http.Tests.Ask := { postcode = "IV27 4AA", grams = 1000 }
  let quotes := Http.Path.from "quotes" |> .body Http.Tests.Ask
  (Http.Request.to Post quotes ask).map (request =>
    (request.path, Throw.toOption (() => request.json Http.Tests.Ask), quotes.link ask, "${request.headers}"))
    == Some (["quotes"], Some ask, "/quotes", "{ entries = [content-type: application/json] }")
    ∧ (Http.Request.to Get Http.Tests.Paths.search (Some Http.Tests.Stage.Booked)).map (.query)
      == Some [("status", "booked")]
    ∧ Http.Tests.told (Http.Test.to Post quotes ask) == (200, "\"quote 1000\"")
test "Routes: a request made from a path with .request takes that request's headers" :=
  let held := (Http.Test.get "/").withHeader "x-user" "ada"
  (Http.Request.to Get (Http.Tests.Paths.parcelsOf |> .request) ("grace", held)).map (request =>
    Http.Tests.told { request | path = ["admin", ..request.path] })
    == Some (200, "\"ada reads grace's parcels\"")
test "Routes: a request made from a path with .request leaves out that request's query, and takes its body for a .body hole's" :=
  let held := Http.Test.request Post "/elsewhere?day=2&unit=kg" "held".utf8
  let days := Http.Path.from "rates" |> .query (Http.Hole.text "day") |> .request
  let quotes := Http.Path.from "quotes" |> .body Text |> .request
  [None, Some "3"].map (day =>
    (Http.Request.to Get days (day, held)).map (request => (request.method.name, request.path, request.query)))
    == [Some ("GET", ["rates"], []), Some ("GET", ["rates"], [("day", "3")])]
    ∧ (Http.Request.to Post quotes ("asked", held)).map (request => (request.body, request.headers.entries))
      == Some ("held".utf8, [])
    ∧ Fail.toResult (() => (Http.Test.to Get days (None, held)).query) == Ok []
test "Routes: a slash at the end is said on purpose, and an empty hole isn't one" :=
  let list := Http.Path.from "items" |> .slash
  let one := Http.Path.from "items" |> .hole (Http.Hole.text "name")
  let slashed := one |> .slash |> .query (Http.Hole.text "key")
  let routes: Http.Routes _ :=
    [Http.Route.on Get slashed ((name, _) => Http.ok name), Http.Route.fixed Get list (() => Http.ok "all")]
  (list.link, slashed.address ("a", Some "k"), slashed.address ("", None), one.address "", Http.Path.root.slash.link)
    == ("/items/", Some "/items/a/?key=k", None, None, "/")
    ∧ ["/items/a/", "/items/", "/items/a", "/items"].map (target =>
      let (path, query) := Http.Test.target target
      (routes.answer { Http.Test.get "/" | path, query }).status.code)
      == [200, 200, 404, 404]

test "Http.Link.segmentFaults: one piece of an address, and nothing that would be sent as %2F" :=
  ["items", "a b", "é", "v1/items", "items/", "", ".", "..", "a?b=c"].map (text =>
    (Http.Link.segmentFaults text).length)
    == [0, 0, 0, 1, 1, 1, 1, 1, 1]

test "Routes: holes with no address make no request" :=
  ["", ".", "..", "a.b"].map (user => (Http.Request.to Get Http.Tests.Paths.parcelsOf user).isSome)
    == [False, False, False, True]
test "Routes: routes.answer is one request to its answer, refusals and all" :=
  [Http.Test.get "/parcels/7", Http.Test.get "/nowhere", Http.Test.postText "/quotes" "{"].map (request =>
    (Http.Tests.parcelRoutes.answer request).status.code)
    == [200, 404, 400]
    ∧ (Http.Tests.parcelRoutes.answer (Http.Test.get "/nowhere")).body.toText
      == Some "{\"code\":\"no_such_route\",\"message\":\"nothing here\"}"
test "Routes: a hidden route is found" :=
  Http.Tests.hiding.hidden == [{ route = "GET /users/me", hiddenBy = "GET /users/{user: Text}" }]
test "Routes: the parcel routes hide nothing, though /parcels/new follows a hole" :=
  Http.Tests.parcelRoutes.hidden == []
test "Routes: a Get route answers HEAD with the same status and headers, and its handler sees HEAD" :=
  let got := Http.Tests.heads.answer (Http.Test.get "/parcels/7")
  let head := Http.Tests.heads.answer (Http.Test.request Http.Method.Head "/parcels/7" Bytes.empty)
  (got.status.code, got.headers.get "cache-control", Http.Tests.bodyText got)
    == (200, Some "no-store", "\"parcel 7 by GET\"")
    ∧ (head.status.code, head.headers.get "cache-control", Http.Tests.bodyText head)
      == (200, Some "no-store", "\"parcel 7 by HEAD\"")
test "Routes: a Head route wins over the Get route before it, and neither hides the other" :=
  [Http.Method.Head, Get].map (method =>
    (Http.Tests.heads.answer (Http.Test.request method "/parcels/new" Bytes.empty)).status.code)
    == [204, 200]
    ∧ Http.Tests.heads.hidden == []
test "Routes: HEAD where no route takes GET is a 405, and allow has HEAD only beside GET" :=
  let refused := Http.Tests.heads.answer (Http.Test.request Http.Method.Head "/parcels/7/refund" Bytes.empty)
  (refused.status.code, refused.headers.get "allow") == (405, Some "POST")
    ∧ (Http.Tests.heads.answer (Http.Test.postText "/parcels/7" "")).headers.get "allow" == Some "GET, HEAD"
    ∧ (Http.Tests.heads.answer (Http.Test.postText "/parcels/new" "")).headers.get "allow" == Some "GET, HEAD"
    ∧ (Http.Tests.heads.answer (Http.Test.request Http.Method.Head "/nowhere" Bytes.empty)).status.code == 404
test "Routes: lineFor names the route that answers, in the service's words" :=
  [
    Http.Test.get "/parcels/7",
    Http.Test.request Http.Method.Head "/parcels/7" Bytes.empty,
    Http.Test.request Http.Method.Head "/parcels/new" Bytes.empty,
    Http.Test.postText "/parcels/7" "",
    Http.Test.get "/nowhere"
  ].map
    (Http.Routes.lineFor Http.Tests.heads)
    == [Some "GET /parcels/{id: ParcelId}", Some "GET /parcels/{id: ParcelId}", Some "HEAD /parcels/new", None, None]
test "Routes: an address escaped as a browser's encodeURIComponent writes it, or not at all, reaches the same route" :=
  [Http.Test.get "/users/ada%40example.com/parcels", Http.Test.get "/users/ada@example.com/parcels"].map (request =>
    Http.Tests.bodyText (Http.Tests.admin.answer request))
    == List.replicate 2 "\"nobody reads ada@example.com's parcels\""
    ∧ Http.Tests.Paths.parcelsOf.link "ada@example.com" == "/users/ada@example.com/parcels"

def Http.Tests.Stage.spelling: Spelling Http.Tests.Stage := Spelling.of Http.Tests.Stage.name

def Http.Tests.Paths.staged: Http.Path (Option Http.Tests.Stage) :=
  Http.Path.from "parcels" |> .query (Http.Hole.spelled "stage" Http.Tests.Stage.spelling)

def Http.Tests.stagedRoutes: Http.Routes e :=
  [Http.Route.on Get Http.Tests.Paths.staged (stage => Http.ok ((stage.map Http.Tests.Stage.name).getOrElse "all"))]

test "Hole.spelled: a query of one of the words, and a 400 that lists them" :=
  Http.Tests.Paths.staged.link (Some Http.Tests.Stage.Booked) == "/parcels?stage=booked"
    ∧ [Http.Test.get "/parcels?stage=delivered", Http.Test.get "/parcels", Http.Test.get "/parcels?stage=Booked"].map
      (request => (Http.Tests.stagedRoutes.answer request).body.toText.getOr "")
      == ["\"delivered\"", "\"all\"",
        "{\"code\":\"bad_query\",\"message\":\"stage: expected \\\"booked\\\" or \\\"delivered\\\", got 'Booked'\"}"]
    ∧ Http.Tests.stagedRoutes.describe == ["GET /parcels ?stage: booked|delivered"]

def Http.Tests.Paths.stages: Http.Path (List Http.Tests.Stage, Option Nat) :=
  Http.Path.from "parcels"
    |> .queryAll (Http.Hole.spelled "stage" Http.Tests.Stage.spelling)
    |> .query (Http.Hole.nat "limit")

def Http.Tests.stagesRoutes: Http.Routes e := [
  Http.Route.on Get Http.Tests.Paths.stages ((stages, limit) =>
    Http.ok "${(stages.map Http.Tests.Stage.name).joinWith ", "}; ${limit}")
]

test "Path.queryAll: a parameter given several times, once, and not at all" :=
  let told := (request: Http.Request) => Http.Tests.bodyText (Http.Tests.stagesRoutes.answer request)
  [
        Http.Test.get "/parcels?stage=delivered&limit=5&stage=booked",
        Http.Test.get "/parcels?stage=booked",
        Http.Test.get "/parcels",
        Http.Test.get "/parcels?stage=booked&stage=lost"
      ].map told
    == ["\"delivered, booked; Some 5\"", "\"booked; None\"", "\"; None\"",
      "{\"code\":\"bad_query\",\"message\":\"stage: expected \\\"booked\\\" or \\\"delivered\\\", got 'lost'\"}"]
    ∧ Http.Tests.stagesRoutes.describe == ["GET /parcels ?stage: [booked|delivered] ?limit: Nat"]

test "Path.queryAll: a link repeats the parameter, and reads back" :=
  let asks: List (List Http.Tests.Stage, Option Nat) := [
    ([Http.Tests.Stage.Delivered, Http.Tests.Stage.Booked], Some 5),
    ([Http.Tests.Stage.Booked, Http.Tests.Stage.Booked], None),
    ([], None)
  ]
  asks.map Http.Tests.Paths.stages.link
    == ["/parcels?stage=delivered&stage=booked&limit=5", "/parcels?stage=booked&stage=booked", "/parcels"]
    ∧ asks.all (ask => Http.Tests.Paths.stages.parse (Http.Tests.Paths.stages.link ask) == Some ask)

test "Path.query: of a parameter given twice the first counts, and one the path doesn't name is ignored" :=
  [
    Http.Test.get "/parcels?stage=booked&stage=delivered",
    Http.Test.get "/parcels?stage=booked&stage=lost",
    Http.Test.get "/parcels?stage=booked&colour=red"
  ].map
    (request => Http.Tests.bodyText (Http.Tests.stagedRoutes.answer request))
    == List.replicate 3 "\"booked\""

test "Hole.wordFaults: a word that is no segment" :=
  Http.Hole.wordFaults (Spelling.of (flag => if flag then ".." else "off"))
    == ["\"..\" is a word of the spelling, and no segment of an address can be written so"]

def Http.Tests.refundForm: Http.Path (Text, List (Text, Text)) :=
  Http.Path.from "charges" |> .hole (Http.Hole.text "id") |> .at "refunds" |> .form

def Http.Tests.formRoutes: Http.Routes e := [
  Http.Route.on Post Http.Tests.refundForm ((id, fields) =>
    Http.ok "${id}: ${(fields.lookup "amount").getOr "all"}, ${fields.length} fields")
]

test "Path.form: a request made from the path has the form and says so, and the route reads it back" :=
  let request :=
    Http.Request.printed Post Http.Tests.refundForm ("ch_1", [("amount", "5"), ("metadata[case]", "a&b c")])
  (request.body.toText, request.headers.getAll "content-type")
    == (Some "amount=5&metadata%5Bcase%5D=a%26b+c", ["application/x-www-form-urlencoded"])
    ∧ Http.Tests.bodyText (Http.Tests.formRoutes.answer request) == "\"ch_1: 5, 2 fields\""
    ∧ Http.Tests.formRoutes.describe == ["POST /charges/{id: Text}/refunds body: form"]

test "Path.form: a body that is no form is a 400, and none at all is a form with no fields" :=
  ["amount=%", ""].map (body =>
    let response := Http.Tests.formRoutes.answer (Http.Test.postText "/charges/ch_1/refunds" body)
    (response.status.code, Http.Tests.bodyText response))
    == [
      (400, Http.Tests.refusal "bad_body" "the body is no form: it has a bad escape, or text that isn't UTF-8"),
      (200, "\"ch_1: all, 0 fields\"")
    ]
