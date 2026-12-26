import Http.Method (Head)
import Http.Segment (Fixed, Typed)
import Described.Shape (
  SNat,
  SInt,
  SCount,
  SText,
  SFormatted,
  SWords,
  SOpenWords,
  SBool,
  SList,
  SOption,
  SNotNull,
  SByHand,
  SMap,
  SRecord,
  SUnion,
  SRef,
  SAny
)
import Described.Written (Bounded, Digits, Quoted, BoundedOrQuoted, DigitsOrQuoted, QuotedOrDigits)
import Http.OpenApi.Scheme (Bearer, Basic, ApiKey)

--| A description of a service for other tools, from its routes: an
--| OpenAPI 3.1 document (https://spec.openapis.org/oas/v3.1.0.html), which
--| documentation pages and client generators read.
--|
--|   import Std (Http, Json)
--|   import Std.Http.Method (Get)
--|
--|   def routes: Http.Routes e :=
--|     [Http.Route.on Get (Http.Path.from "zones" |> .hole (Http.Hole.nat "id")) (id => Http.ok "zone ${id}")]
--|
--|   def described: Json := Http.OpenApi.document "Zones" "1" routes
--|
--|   test "what the service takes" :=
--|     Http.OpenApi.operations described == ["GET /zones/{id}", "HEAD /zones/{id}"] ∧ Http.OpenApi.undefined described == []
--|
--| `described.toText` is the document, for a file or for a route of the
--| service's own; nothing serves it unless the service says so.
--|
--| The document says what the routes themselves know:
--|
--| - each address and method, with `HEAD` beside every `GET`, which a `Get`
--|   route answers too;
--| - each path and query parameter, with the schema of its hole
--|   (`Hole.nat` is a whole number from 0, `Hole.text` a string,
--|   `Hole.date` and `Hole.instant` strings whose `format` is `date` and
--|   `date-time`), and an array for a parameter given any number of times
--|   (`.queryAll`);
--| - each request body's schema, from its type's JSON shape, under
--|   `components`: a record is an object, a union one object for each
--|   constructor told apart by its tag, a `SafeNat` a whole number up to
--|   9007199254740991, an `Instant` a string whose `format` is `date-time`
--|   and a `Date` one whose `format` is `date`;
--| - the refusals the library itself gives: 400 where a route reads a body
--|   or a query, and 500 for a handler that fails, both with the body every
--|   refusal has ([`Http.ApiError`]);
--| - for a route made from an [`Http.Endpoint`] ([`Http.Route.serving`]),
--|   its answer's status and schema, and the same of the refusal it has a
--|   type for.
--|
--| Of any other route it doesn't say what the handler answers, nor of any
--| route which refusals a handler throws: a handler gives an
--| [`Http.Response`], whose type has forgotten what was written into it, so
--| those are left out rather than guessed. A route whose answer isn't JSON can say its content type
--| ([`Http.Route.answers`]), and then has a 200 of that type. Nor does
--| it know which operations need a token: say so with
--| [`Http.OpenApi.securedBy`].
--|
--| Two types with one name and different contents (`Ask` in two
--| namespaces) get an entry each under `components`: the first met keeps
--| the name and a later one has a number after it, `Ask2`, wherever the
--| document refers to it, inside itself included. A type of the service's
--| own called `ApiError` is `ApiError2`, the plain name being the
--| refusals' body. Two types of one name and one content share the one
--| entry: they are written as the same JSON. So a name in the document
--| isn't always the type's own; [`Http.OpenApi.renamed`] lists those that
--| aren't, for a test that wants none.
--|
--| OpenAPI tells paths apart by their fixed parts only: "Templated paths
--| with the same hierarchy but different templated names MUST NOT exist
--| as they are identical" (3.1.0, Paths Object). So routes that differ
--| only in their holes (`/a/{id}` under `Get`, `/a/{name}` under `Delete`)
--| are one entry of `paths`, written with the first one's names, which
--| every operation's parameters there use. Where several of them take one
--| method, and are tried in order, so that a request the first one's
--| holes refuse may fit the next, they are one operation that says what
--| any of them takes: a parameter's schema is `anyOf` the holes' schemas
--| where they differ, and so is the body's.
-- (docs/proposals/openapi.md, step 1)

--| A reference to the schema called `name` under `components`.
def Http.OpenApi.ref (name: Text): Json := JObject [("$ref", JText "#/components/schemas/${name}")]

--| The schema of a whole number in the form `written` writes it in;
--| `signed` for an `Int`.
def Http.OpenApi.wholeWritten (written: Described.Written) (signed: Bool): Json := match written with
  | Quoted | QuotedOrDigits => JObject [
    ("type", JText "string"),
    ("pattern", JText (if signed then "^(0|-?[1-9][0-9]*)$" else "^(0|[1-9][0-9]*)$"))
  ]
  | Digits | DigitsOrQuoted =>
    JObject ([("type", JText "integer")] ++ (if signed then [] else [("minimum", Json.nat 0)]))
  | Bounded | BoundedOrQuoted => JObject [
    ("type", JText "integer"),
    ("minimum", if signed then Json.int (-9007199254740991) else Json.nat 0),
    ("maximum", Json.nat 9007199254740991)
  ]

--| The schema of a whole number written as `written` says; `signed` for an
--| `Int`. One read in quotes or not is either, the form it is written in
--| first: a document describes a type once, for what a service takes and
--| for what it answers.
def Http.OpenApi.whole (written: Described.Written) (signed: Bool): Json :=
  let own := Http.OpenApi.wholeWritten written signed
  match written with
    | BoundedOrQuoted | DigitsOrQuoted => JObject [("anyOf", JList [own, Http.OpenApi.wholeWritten Quoted signed])]
    | QuotedOrDigits => JObject [("anyOf", JList [own, Http.OpenApi.wholeWritten Digits signed])]
    | Bounded | Digits | Quoted => own

--| `schema`, or `null`.
def Http.OpenApi.orNull (schema: Json): Json := JObject [("anyOf", JList [schema, JObject [("type", JText "null")]])]

--| A list of one item, of this schema.
def Http.OpenApi.onlyItem (item: Json): Json :=
  JObject [("type", JText "array"), ("items", item), ("minItems", Json.nat 1), ("maxItems", Json.nat 1)]

--| A record or union as one place in a document's types: `within` is the
--| types it is inside that what it means depends on, innermost first: those
--| its `SRef`s refer to, those theirs do, and so on. Empty for a shape that
--| refers only to itself and what is in it.
type Http.OpenApi.Named = {
  shape: Described.Shape,
  within: List Described.Shape
}

--| The name a record, a union or a reference carries: its type's short
--| name. Empty for other shapes.
def Http.OpenApi.short: (shape: Described.Shape) → Text
  | SRecord name _ => name
  | SUnion name _ _ => name
  | SRef name => name
  | SOpenWords _ _ => ""
  | SCount _ _ => ""
  | _ => ""

--| The names a shape refers to (`SRef`) that aren't among `bound` or the
--| types inside the shape itself, repeats and all.
def Http.OpenApi.free (bound: List Text): (shape: Described.Shape) → List Text
  | SRef name => [if name ∉ bound => name]
  | SList item => Http.OpenApi.free bound item
  | SOption item => Http.OpenApi.free bound item
  | SNotNull item => Http.OpenApi.free bound item
  | SByHand item => Http.OpenApi.free bound item
  | SMap _ item => Http.OpenApi.free bound item
  | SRecord name fields => Http.OpenApi.freeOfFields [name, ..bound] fields
  | SUnion name _ alts => Http.OpenApi.freeOfAlts [name, ..bound] alts
  | SOpenWords _ _ => []
  | SCount _ _ => []
  | _ => []

def Http.OpenApi.freeOfFields (bound: List Text): (fields: List Described.Field) → List Text
  | [] => []
  | [{ name = _, shape, default = _ }, ..rest] => Http.OpenApi.free bound shape ++ Http.OpenApi.freeOfFields bound rest

def Http.OpenApi.freeOfAlts (bound: List Text): (alts: List Described.Alt) → List Text
  | [] => []
  | [{ tag = _, fields }, ..rest] => Http.OpenApi.freeOfFields bound fields ++ Http.OpenApi.freeOfAlts bound rest

--| Of the types `within`, innermost first, those that the names `wanted`
--| refer to, those that these refer to, and so on.
def Http.OpenApi.needed (wanted: List Text): (within: List Described.Shape) → List Described.Shape
  | [] => []
  | [shape, ..outer] =>
    let name := Http.OpenApi.short shape
    if name ∈ wanted then
      [shape, ..Http.OpenApi.needed (wanted.filter (other => other ≠ name) ++ Http.OpenApi.free [] shape) outer]
    else Http.OpenApi.needed wanted outer

--| The place of `shape`, met inside the types `within`.
def Http.OpenApi.Named.of (within: List Described.Shape) (shape: Described.Shape): Http.OpenApi.Named :=
  { shape, within = Http.OpenApi.needed (Http.OpenApi.free [] shape) within }

--| Every record and union in a shape as a place, outermost first, repeats
--| and all; `within` is what the shape itself is inside.
def Http.OpenApi.types (within: List Described.Shape): (shape: Described.Shape) → List Http.OpenApi.Named
  | SRecord name fields => [
    Http.OpenApi.Named.of within (SRecord name fields),
    ..Http.OpenApi.typesOfFields [SRecord name fields, ..within] fields
  ]
  | SUnion name tag alts => [
    Http.OpenApi.Named.of within (SUnion name tag alts),
    ..Http.OpenApi.typesOfAlts [SUnion name tag alts, ..within] alts
  ]
  | SOpenWords _ _ => []
  | SCount _ _ => []
  | SList item => Http.OpenApi.types within item
  | SOption item => Http.OpenApi.types within item
  | SNotNull item => Http.OpenApi.types within item
  | SByHand item => Http.OpenApi.types within item
  | SMap _ item => Http.OpenApi.types within item
  | _ => []

def Http.OpenApi.typesOfFields (within: List Described.Shape): (fields: List Described.Field) → List Http.OpenApi.Named
  | [] => []
  | [{ name = _, shape, default = _ }, ..rest] =>
    Http.OpenApi.types within shape ++ Http.OpenApi.typesOfFields within rest

def Http.OpenApi.typesOfAlts (within: List Described.Shape): (alts: List Described.Alt) → List Http.OpenApi.Named
  | [] => []
  | [{ tag = _, fields }, ..rest] => Http.OpenApi.typesOfFields within fields ++ Http.OpenApi.typesOfAlts within rest

--| `name`, or with the first number from 2 that makes it none of `taken`:
--| `Ask`, `Ask2`, `Ask3`.
def Http.OpenApi.fresh (taken: List Text) (name: Text): Text :=
  if name ∉ taken then name
  else
    ((List.range 2 (taken.length + 3)).map (count => "${name}${count}") |> .find (candidate => candidate ∉ taken))
      |> .getOrElse name

--| Where a schema is being written: the document's names
--| ([`Http.OpenApi.naming`]), the types this place is inside, innermost
--| first, and for each of those its short name and its name in the
--| document, which an `SRef` to it is written as.
type Http.OpenApi.Scope = {
  names: List (Http.OpenApi.Named, Text),
  within: List Described.Shape,
  inside: List (Text, Text)
}

--| The scope outside every type, with these names.
def Http.OpenApi.Scope.of (names: List (Http.OpenApi.Named, Text)): Http.OpenApi.Scope :=
  { names, within = [], inside = [] }

--| The name under `components` of a record or union met here; its short
--| name if the document's names don't have it. For an `SRef`, the name of
--| the enclosing type it refers to.
def Http.OpenApi.Scope.nameOf (scope: Http.OpenApi.Scope): (shape: Described.Shape) → Text
  | SRef name => (scope.inside.lookup name).getOrElse name
  | shape =>
    (scope.names.find (.fst == Http.OpenApi.Named.of scope.within shape)).map (.snd)
      |> .getOrElse (Http.OpenApi.short shape)

--| The scope inside the record or union `shape`.
def Http.OpenApi.Scope.entering (scope: Http.OpenApi.Scope) (shape: Described.Shape): Http.OpenApi.Scope := {
  names = scope.names,
  within = [shape, ..scope.within],
  inside = [(Http.OpenApi.short shape, scope.nameOf shape), ..scope.inside]
}

--| The schema of a text that `list`, `enum` or `examples`, gives words for,
--| with the name of the type whose constructors they are, if it has one,
--| as its `title`.
def Http.OpenApi.words (name: Option Text) (list: Text) (words: List Text): Json :=
  let title := name.toList.map (name => ("title", JText name))
  JObject ([("type", JText "string")] ++ title ++ [(list, JList (words.map JText))])

--| The schema of the JSON a shape is written as, where the shape is used:
--| a record or a union is a reference to its entry under `components`
--| ([`Http.OpenApi.entries`]), by its name in `scope`. An option is its
--| item or `null`; one whose item may itself be `null` is a list of the
--| one item, or `null`, as [`Json.Codec`] writes it. A map says what its
--| keys are, unless they are any text.
def Http.OpenApi.schemaIn (scope: Http.OpenApi.Scope): (shape: Described.Shape) → Json
  | SNat written => Http.OpenApi.whole written False
  | SInt written => Http.OpenApi.whole written True
  | SCount unit format =>
    let named := match format with
      | Some format => [("format", JText format)]
      | None => []
    JObject ([("type", JText "integer")] ++ named ++ [("description", JText "A whole number of ${unit}")])
  | SText => JObject [("type", JText "string")]
  | SFormatted format => JObject [("type", JText "string"), ("format", JText format)]
  | SWords name words => Http.OpenApi.words name "enum" words
  -- No `enum`, which would promise that no other word comes.
  | SOpenWords name words => Http.OpenApi.words name "examples" words
  | SBool => JObject [("type", JText "boolean")]
  | SList item => JObject [("type", JText "array"), ("items", Http.OpenApi.schemaIn scope item)]
  | SOption item =>
    let schema := Http.OpenApi.schemaIn scope item
    Http.OpenApi.orNull (if Json.nullable item then Http.OpenApi.onlyItem schema else schema)
  | SNotNull (SOption item) =>
    let schema := Http.OpenApi.schemaIn scope item
    if Json.nullable item then Http.OpenApi.onlyItem schema else schema
  | SNotNull item => Http.OpenApi.schemaIn scope item
  | SByHand item => Http.OpenApi.schemaIn scope item
  | SMap keys item =>
    let names := match keys with
      | SText => []
      | _ => [("propertyNames", Http.OpenApi.schemaIn scope keys)]
    JObject ([("type", JText "object")] ++ names ++ [("additionalProperties", Http.OpenApi.schemaIn scope item)])
  | SRecord name fields => Http.OpenApi.ref (scope.nameOf (SRecord name fields))
  | SUnion name tag alts => Http.OpenApi.ref (scope.nameOf (SUnion name tag alts))
  | SRef name => Http.OpenApi.ref (scope.nameOf (SRef name))
  | SAny => JObject []

--| [`Http.OpenApi.schemaIn`] for a shape on its own, where every type has
--| its short name.
def Http.OpenApi.schema (shape: Described.Shape): Json := Http.OpenApi.schemaIn (Http.OpenApi.Scope.of []) shape

--| The schema of each field under its key. An optional field may be left
--| out or `null`, unless its shape says that `null` is refused (a
--| [`Json.Replace`]); one with a default, whose missing key means the default,
--| is written as an option outside a record is.
def Http.OpenApi.properties (scope: Http.OpenApi.Scope): (fields: List Described.Field) → List (Text, Json)
  | [] => []
  | [{ name, shape = SOption item, default }, ..rest] =>
    let field: Described.Field := { name, shape = SOption item, default }
    let schema :=
      if Json.boxed field then Http.OpenApi.schemaIn scope (SOption item)
      -- The item's own schema says whether `null` is one of its values.
      else if Json.nullable item then
        Http.OpenApi.schemaIn scope item
      else Http.OpenApi.orNull (Http.OpenApi.schemaIn scope item)
    [(name, schema), ..Http.OpenApi.properties scope rest]
  | [{ name, shape, default = _ }, ..rest] =>
    [(name, Http.OpenApi.schemaIn scope shape), ..Http.OpenApi.properties scope rest]

--| The keys that must be there: of the fields that aren't optional and
--| have no default.
def Http.OpenApi.required: (fields: List Described.Field) → List Json
  | [] => []
  | [{ name = _, shape = SOption _, default = _ }, ..rest] => Http.OpenApi.required rest
  | [{ name, shape = _, default = None }, ..rest] => [JText name, ..Http.OpenApi.required rest]
  | [_, ..rest] => Http.OpenApi.required rest

--| An object with these fields, after the entries `first` (a union's tag),
--| whose keys `tagged` must be there too.
def Http.OpenApi.object (scope: Http.OpenApi.Scope) (fields: List Described.Field)
    (first: List (Text, Json)) (tagged: List Json):
    Json :=
  JObject [
    ("type", JText "object"),
    ("properties", JObject (first ++ Http.OpenApi.properties scope fields)),
    ("required", JList (tagged ++ Http.OpenApi.required fields))
  ]

--| One object for each constructor: its fields, and the tag that says
--| which it is. The constructor for unknown tags has any tag but the
--| others', so that an object is of one of them only (`oneOf`).
def Http.OpenApi.alts (scope: Http.OpenApi.Scope) (tag: Text) (alts: List Described.Alt): List Json :=
  let known := alts.filter (alt => !(alt.keepsTag tag)) |> .map (alt => JText alt.tag)
  let other := JObject [("type", JText "string"), ("not", JObject [("enum", JList known)])]
  alts.map (alt =>
    if alt.keepsTag tag then Http.OpenApi.object scope [] [(tag, other)] [JText tag]
    else Http.OpenApi.object scope alt.fields [(tag, JObject [("const", JText alt.tag)])] [JText tag])

--| The entries under `components` for a shape met in `scope`: one for each
--| record and union in it, by its name there, outermost first. A type
--| inside itself (`SRef`) adds nothing: its entry is the one it is inside.
def Http.OpenApi.entries (scope: Http.OpenApi.Scope): (shape: Described.Shape) → List (Text, Json)
  | SRecord name fields =>
    let inner := scope.entering (SRecord name fields)
    [
      (scope.nameOf (SRecord name fields), Http.OpenApi.object inner fields [] []),
      ..Http.OpenApi.entriesOfFields inner fields
    ]
  | SUnion name tag alts =>
    let inner := scope.entering (SUnion name tag alts)
    [
      (scope.nameOf (SUnion name tag alts), JObject [("oneOf", JList (Http.OpenApi.alts inner tag alts))]),
      ..Http.OpenApi.entriesOfAlts inner alts
    ]
  | SList item => Http.OpenApi.entries scope item
  | SOption item => Http.OpenApi.entries scope item
  | SNotNull item => Http.OpenApi.entries scope item
  | SByHand item => Http.OpenApi.entries scope item
  | SMap _ item => Http.OpenApi.entries scope item
  | SOpenWords _ _ => []
  | SCount _ _ => []
  | _ => []

def Http.OpenApi.entriesOfFields (scope: Http.OpenApi.Scope): (fields: List Described.Field) → List (Text, Json)
  | [] => []
  | [{ name = _, shape, default = _ }, ..rest] =>
    Http.OpenApi.entries scope shape ++ Http.OpenApi.entriesOfFields scope rest

def Http.OpenApi.entriesOfAlts (scope: Http.OpenApi.Scope): (alts: List Described.Alt) → List (Text, Json)
  | [] => []
  | [{ tag = _, fields }, ..rest] => Http.OpenApi.entriesOfFields scope fields ++ Http.OpenApi.entriesOfAlts scope rest

--| The scope a place is met in.
def Http.OpenApi.Named.scope (place: Http.OpenApi.Named) (names: List (Http.OpenApi.Named, Text)): Http.OpenApi.Scope :=
  place.within.reverse.foldLeft (Http.OpenApi.Scope.of names) (.entering)

--| The places in `names`, each now with a number that it shares with the
--| places of its short name whose entries are written alike when every
--| place is called what `names` calls it.
def Http.OpenApi.tellApart (names: List (Http.OpenApi.Named, Text)): List (Http.OpenApi.Named, Text) :=
  let entries := names.map (named =>
    (
      Http.OpenApi.short named.fst.shape,
      (Http.OpenApi.entries (named.fst.scope names) named.fst.shape).head.map (.snd)
    ))
  let kinds := entries.unique
  names.zipWith entries (named entry => (named.fst, "${kinds.indexOf entry}"))

--| [`Http.OpenApi.tellApart`] until it tells no more places apart. `kinds` is how
--| many kinds `names` has, and each round finds more of them or is the
--| last, so `rounds` need be no more than the number of places.
def Http.OpenApi.tellAllApart (names: List (Http.OpenApi.Named, Text)) (kinds: Nat):
    (rounds: Nat) → List (Http.OpenApi.Named, Text)
  | Zero => names
  | Succ rounds =>
    if kinds == names.length then names
    else
      let next := Http.OpenApi.tellApart names
      let found := (next.map (.snd)).unique.length
      if found == kinds then names else Http.OpenApi.tellAllApart next found rounds

--| The name under `components` of each place in `types`, in the order
--| first met. Places of one short name that mean the same JSON have one
--| name, wherever they were met: of two types that hold each other, each
--| is met on its own and inside the other. The first kind of a short name
--| has that name; a later one has the name with a number, which is no
--| type's own short name and no other entry's. `ApiError` is kept for the
--| refusals' body.
-- Two places mean the same JSON when following their references never finds a
-- difference. So all places of a short name start as one kind, and a kind is
-- split while the entries of its places, references written as kinds, differ.
def Http.OpenApi.naming (types: List Http.OpenApi.Named): List (Http.OpenApi.Named, Text) :=
  let places := types.unique
  let own := ["ApiError", ..places.map (place => Http.OpenApi.short place.shape)]
  let alike := places.map (place => (place, Http.OpenApi.short place.shape))
  let kinds := Http.OpenApi.tellAllApart alike (alike.map (.snd)).unique.length places.length
  let named: List (Text, Text, Text) := kinds.foldLeft [] (named entry =>
    let (place, kind) := entry
    let short := Http.OpenApi.short place.shape
    if named.any (.fst == kind) then named
    else if short ≠ "ApiError" ∧ ¬named.any (.snd.fst == short) then named ++ [(kind, short, short)]
    else named ++ [(kind, short, Http.OpenApi.fresh (own ++ named.map (.snd.snd)) short)])
  kinds.map (entry =>
    (entry.fst, (named.lookup entry.snd).map (.snd) |> .getOrElse (Http.OpenApi.short entry.fst.shape)))

--| The entries without a later one of a name already there.
def Http.OpenApi.firstOfEach (entries: List (Text, Json)): List (Text, Json) :=
  entries.foldLeft [] (kept entry => if kept.any (.fst == entry.fst) then kept else kept ++ [entry])

--| The body every refusal has ([`Http.ApiError`]), as a schema.
def Http.OpenApi.apiError: Json := JObject [
  ("type", JText "object"),
  (
    "properties",
    JObject [
      ("code", JObject [("type", JText "string")]),
      ("message", JObject [("type", JText "string")]),
      ("details", JObject [])
    ]
  ),
  ("required", JList [JText "code", JText "message"])
]

--| A response that is a refusal.
def Http.OpenApi.refusal (description: Text): Json := JObject [
  ("description", JText description),
  ("content", JObject [("application/json", JObject [("schema", Http.OpenApi.ref "ApiError")])])
]

--| The names of the document for these body shapes, and the scope
--| outside every type.
def Http.OpenApi.scopeOf (shapes: List Described.Shape): Http.OpenApi.Scope :=
  Http.OpenApi.Scope.of (Http.OpenApi.naming (shapes.flatMap (Http.OpenApi.types [])))

--| The entries under `components` for these shapes together: one for each
--| record and union in them, outermost first. Types of one short name and
--| different contents have an entry each, the later ones numbered
--| ([`Http.OpenApi.naming`]).
def Http.OpenApi.schemasOf (shapes: List Described.Shape): List (Text, Json) :=
  let scope := Http.OpenApi.scopeOf shapes
  Http.OpenApi.firstOfEach (shapes.flatMap (Http.OpenApi.entries scope))

--| [`Http.OpenApi.schemasOf`] for one shape.
def Http.OpenApi.schemas (shape: Described.Shape): List (Text, Json) := Http.OpenApi.schemasOf [shape]

--| The one schema, or `anyOf` them where they differ. No schema at all
--| is the schema that takes anything.
def Http.OpenApi.anyOf (schemas: List Json): Json :=
  match schemas.foldLeft [] (seen schema => if schema ∈ seen then seen else seen ++ [schema]) with
    | [] => JObject []
    | [only] => only
    | several => JObject [("anyOf", JList several)]

--| One parameter, `place` being `path` or `query`.
def Http.OpenApi.parameter (place: Text) (required: Bool) (name: Text) (schema: Json): Json :=
  JObject [("name", JText name), ("in", JText place), ("required", JBool required), ("schema", schema)]

--| The path parameters of an operation at the path written with
--| `segments`, for routes whose paths are `alike` (each as long as
--| `segments`, with holes at the same places): the names are `segments`'s,
--| and a parameter's schema is what any of the routes' holes there takes.
def Http.OpenApi.pathParameters (scope: Http.OpenApi.Scope):
    (segments: List Http.Segment) → (alike: List (List Http.Segment)) → List Json
  | [], _ => []
  | [Fixed _, ..rest], alike => Http.OpenApi.pathParameters scope rest (alike.map (.drop 1))
  | [Typed name _ _ _ _, ..rest], alike =>
    let schemas := alike.filterMap (match some
      | [Typed _ _ _ _ shape, .._] => Http.OpenApi.schemaIn scope shape)
    [
      Http.OpenApi.parameter "path" True name (Http.OpenApi.anyOf schemas),
      ..Http.OpenApi.pathParameters scope rest (alike.map (.drop 1))
    ]

--| A route's path as OpenAPI tells paths apart: its fixed parts, and
--| `None` for a hole, whatever its name and kind.
def Http.OpenApi.template (route: Http.Route e): List (Option Text) :=
  route.shape.map (match
    | Fixed text => Some text
    | Typed _ _ _ _ _ => None)

--| A route's address as OpenAPI writes it: `/zones/{id}`.
def Http.OpenApi.address (route: Http.Route e): Text :=
  "/"
    ++ (route.shape.map (match
      | Fixed text => text
      | Typed name _ _ _ _ => "{${name}}")
      |> Text.join '/')

--| `text` with its first letter a capital.
def Http.OpenApi.capital (text: Text): Text := match text.toList with
  | [first, ..rest] => Text.fromList [first.toAsciiUpper, ..rest]
  | [] => text

--| A name for a route under `method`: `postQuotes`, `getZonesById`,
--| `getRoot` for `/`. Other characters than letters and digits are left
--| out of it.
def Http.OpenApi.name (method: Http.Method) (route: Http.Route e): Text :=
  let word := (text: Text) => Http.OpenApi.capital (Text.fromList (text.toList.filter (.isAsciiAlphanumeric)))
  let words := route.shape.map (match
    | Fixed text => word text
    | Typed name _ _ _ _ => "By" ++ word name)
  method.name.toAsciiLower ++ (if words.isEmpty then "Root" else Text.concat words)

--| What is known of the routes `alike` (at least one; of one template,
--| all listed under `method`, in the order they are tried) as one
--| operation at the path written with `named`'s names: its parameters,
--| its body, the content type of an answer that says it
--| ([`Http.Route.answers`]), the answers of an [`Http.Endpoint`], and the
--| library's own refusals, under the name `id`. Where the routes differ, it
--| says what any of them takes. `HEAD` is the `Get` routes' without a
--| body in the answers.
def Http.OpenApi.operation (scope: Http.OpenApi.Scope) (method: Http.Method) (id: Text)
    (named: Http.Route e) (alike: List (Http.Route e)):
    Json :=
  let queries := alike.flatMap (.query)
  let queryNames := queries.foldLeft [] (seen hole => if hole.name ∈ seen then seen else seen ++ [hole.name])
  let parameters :=
    Http.OpenApi.pathParameters scope named.shape (alike.map (.shape))
      ++ queryNames.map (name =>
        Http.OpenApi.parameter "query" False name
          (Http.OpenApi.anyOf
            (queries.filter (.name == name) |> .map (hole => Http.OpenApi.schemaIn scope hole.shape))))
  let bodies := alike.filter (.body.isSome)
  let bodyOf := (isForm: Bool) (contentType: Text) =>
    let shapes := bodies.filter (.bodyIsForm == isForm) |> .filterMap (.body)
    if shapes.isEmpty then []
    else [(contentType, JObject [("schema", Http.OpenApi.anyOf (shapes.map (Http.OpenApi.schemaIn scope)))])]
  let body :=
    if bodies.isEmpty then []
    else
      [
        (
          "requestBody",
          JObject [
            ("required", JBool (alike.all (.body.isSome))),
            ("content", JObject (bodyOf False "application/json" ++ bodyOf True "application/x-www-form-urlencoded"))
          ]
        )
      ]
  let texts := (alike.filterMap (.contentType)).unique
  -- Bytes have no schema: "Content transferred in binary (octet-stream) MAY omit `schema`",
  -- and `format: binary` was 3.0's (3.1.0, Media Type Object, Considerations for File Uploads).
  let asText := texts.map (text =>
    if alike.any (route => route.contentType == Some text ∧ route.answersInBytes) then (text, JObject [])
    else (text, JObject [("schema", JObject [("type", JText "string")])]))
  let typed := alike.flatMap (.answersWith)
  let shapes := (code: Nat) => typed.filter (.status.code == code) |> .filterMap (.shape)
  -- The answers of one status: `ours` is the schema of the library's own refusal, where it gives one.
  let answers := (code: Nat) (description: Text) (ours: List Json) =>
    let schemas := ours ++ (shapes code).map (Http.OpenApi.schemaIn scope)
    let content :=
      (if code == 200 then asText else [])
        ++ (if schemas.isEmpty then [] else [("application/json", JObject [("schema", Http.OpenApi.anyOf schemas)])])
    (
      "${code}",
      JObject
        ([("description", JText description)]
          ++ (if method.name == "HEAD" ∨ content.isEmpty then [] else [("content", JObject content)]))
    )
  let ownRefusal := Http.OpenApi.ref "ApiError"
  let unread := ¬bodies.isEmpty ∨ ¬queries.isEmpty
  let codes := ((if texts.isEmpty then [] else [200]) ++ typed.map (.status.code)).unique
  let known :=
    codes.filter (code => code ≠ 500 ∧ ¬(unread ∧ code == 400))
      |> .map (code => answers code (if code < 300 then "The answer." else "Refused.") [])
  let badly :=
    if unread then [answers 400 "The body or the query doesn't read: the codes bad_body and bad_query." [ownRefusal]]
    else []
  JObject
    ([("operationId", JText id)]
      ++ (if parameters.isEmpty then [] else [("parameters", JList parameters)])
      ++ body
      ++ [
        (
          "responses",
          JObject
            ((known ++ badly ++ [answers 500 "The service failed: the code internal." [ownRefusal]]).sortOn (.fst))
        )
      ])

--| The methods a route is listed under: its own, and `HEAD` for a `Get`
--| route where no route of `routes` takes `HEAD` at its path.
def Http.OpenApi.methods (routes: List (Http.Route e)) (route: Http.Route e): List Http.Method :=
  let template := Http.OpenApi.template route
  let headed := routes.any (other => other.method.name == "HEAD" ∧ Http.OpenApi.template other == template)
  if route.method.name == "GET" ∧ ¬headed then [route.method, Head] else [route.method]

--| The routes `alike`, all of one template, each with every method it is
--| listed under.
def Http.OpenApi.listed (routes alike: List (Http.Route e)): List (Http.Method, Http.Route e) :=
  [for route in alike, method in Http.OpenApi.methods routes route => (method, route)]

--| The methods of some listed routes, each once, in the order first met.
def Http.OpenApi.methodsOf (listed: List (Http.Method, Http.Route e)): List Http.Method :=
  listed.foldLeft [] (seen entry => if seen.any (.name == entry.fst.name) then seen else seen ++ [entry.fst])

--| The same list with no name twice: the first of a name keeps it, and a
--| later one has a number after it ([`Http.OpenApi.fresh`]) that makes it
--| no other entry's name, before or after numbering. OpenAPI asks it of
--| operations: "The id MUST be unique among all operations described in
--| the API" (3.1.0, Operation Object, `operationId`).
def Http.OpenApi.eachOnce (names: List (key, Text)): List (key, Text) :=
  let own := names.map (.snd)
  names.foldLeft [] (done entry =>
    if done.any (.snd == entry.snd) then done ++ [(entry.fst, Http.OpenApi.fresh (own ++ done.map (.snd)) entry.snd)]
    else done ++ [entry])

--| The entry of `paths` for the routes `alike`, all of one template and
--| `first` the first of them: the address with `first`'s names, and one
--| operation for each method any of them is listed under, named as `ids`
--| says for the template and the method's name.
def Http.OpenApi.path (scope: Http.OpenApi.Scope) (ids: List ((List (Option Text), Text), Text))
    (routes: List (Http.Route e)) (first: Http.Route e) (alike: List (Http.Route e)):
    (Text, Json) :=
  let listed := Http.OpenApi.listed routes alike
  (
    Http.OpenApi.address first,
    JObject
      ((Http.OpenApi.methodsOf listed).map (method =>
        (
          method.name.toAsciiLower,
          Http.OpenApi.operation scope method
            ((ids.lookup (Http.OpenApi.template first, method.name)).getOrElse (Http.OpenApi.name method first))
            first
            (listed.filter (.fst.name == method.name) |> .map (.snd))
        )))
  )

--| The shapes of all JSON the routes say they take or answer with: every
--| request body's, then every answer's ([`Http.Route.serving`]).
def Http.OpenApi.shapesOf (routes: Http.Routes e): List Described.Shape :=
  routes.filterMap (.body) ++ routes.flatMap (.answersWith.filterMap (.shape))

--| An OpenAPI 3.1 document for `routes`, as JSON: `.toText` writes it.
--| `title` and `version` are the service's own, which the document must
--| have. Routes that differ only in their holes are one entry of `paths`,
--| in the order the paths first appear, and those of them that take one
--| method are one operation. An operation's id is its
--| [`Http.OpenApi.name`], with a number after it where an earlier
--| operation has that name (`/a-b` and `/ab` under `Get` are `getAb` and
--| `getAb2`). The file doc says what is in it and what isn't.
def Http.OpenApi.document (title version: Text) (routes: Http.Routes e): Json :=
  let bodies := Http.OpenApi.shapesOf routes
  let scope := Http.OpenApi.scopeOf bodies
  let firsts := routes.foldLeft [] (seen route =>
    if seen.any (first => Http.OpenApi.template first == Http.OpenApi.template route) then seen else seen ++ [route])
  let alike := (first: Http.Route e) =>
    routes.filter (route => Http.OpenApi.template route == Http.OpenApi.template first)
  let ids :=
    Http.OpenApi.eachOnce
      [ for first in firsts,
            method in Http.OpenApi.methodsOf (Http.OpenApi.listed routes (alike first)) =>
        ((Http.OpenApi.template first, method.name), Http.OpenApi.name method first) ]
  let paths := firsts.map (first => Http.OpenApi.path scope ids routes first (alike first))
  JObject [
    ("openapi", JText "3.1.0"),
    ("info", JObject [("title", JText title), ("version", JText version)]),
    ("paths", JObject paths),
    (
      "components",
      JObject [("schemas", JObject ([("ApiError", Http.OpenApi.apiError)] ++ Http.OpenApi.schemasOf bodies))]
    )
  ]

--| The types of `routes`' bodies and answers whose name in the document isn't their
--| own, each with the name it has there: `[("Ask", "Ask2")]`. Empty
--| unless two types of one short name differ, or one is called
--| `ApiError`; a service that wants every name its own tests for that.
def Http.OpenApi.renamed (routes: Http.Routes e): List (Text, Text) :=
  (Http.OpenApi.scopeOf (Http.OpenApi.shapesOf routes)).names.filterMap (named =>
    let short := Http.OpenApi.short named.fst.shape
    if named.snd == short then None else Some (short, named.snd))

-- Reading a document back, for a service's tests

--| Every schema name a document refers to (`"$ref":
--| "#/components/schemas/Ask"` is `Ask`), in order, repeats and all.
def Http.OpenApi.references: (json: Json) → List Text
  | JObject fields => Http.OpenApi.referencesOfFields fields
  | JList items => Http.OpenApi.referencesOfItems items
  | _ => []

def Http.OpenApi.referencesOfFields: (fields: List (Text, Json)) → List Text
  | [] => []
  | [("$ref", JText target), ..rest] =>
    [(target.stripPrefix "#/components/schemas/").getOrElse target, ..Http.OpenApi.referencesOfFields rest]
  | [(_, value), ..rest] => Http.OpenApi.references value ++ Http.OpenApi.referencesOfFields rest

def Http.OpenApi.referencesOfItems: (items: List Json) → List Text
  | [] => []
  | [item, ..rest] => Http.OpenApi.references item ++ Http.OpenApi.referencesOfItems rest

--| The schema names a document refers to and doesn't define under
--| `components`: none, for a document of [`Http.OpenApi.document`]'s whose
--| types don't refer to a type outside themselves.
def Http.OpenApi.undefined (document: Json): List Text :=
  let defined := match (document.field "components").flatMap (.field "schemas") with
    | Some (JObject entries) => entries.map (.fst)
    | _ => []
  (Http.OpenApi.references document).filter (name => name ∉ defined) |> .unique

--| A document's operations, as method and address: `POST /quotes`.
def Http.OpenApi.operations (document: Json): List Text := match document.field "paths" with
  | Some (JObject paths) => paths.flatMap ((address, item) =>
    match item with
      | JObject operations => operations.map (operation => "${operation.fst.toAsciiUpper} ${address}")
      | _ => [])
  | _ => []

-- Which operations need a key

--| How a caller shows who they are: a Security Scheme Object of OpenAPI's
--| (3.1.0, §4.8.27).
--|
--| - `Bearer`: a token in `authorization: Bearer TOKEN`, which
--|   [`Http.Request.bearer`] reads.
--| - `Basic`: a user name and a password by HTTP Basic, which
--|   [`Http.Request.basic`] reads.
--| - `ApiKey header`: a key by itself in the header of this name,
--|   `ApiKey "x-api-key"`.
type Http.OpenApi.Scheme = | Bearer | Basic | ApiKey (header: Text)

--| The scheme as the document has it under `components`.
def Http.OpenApi.Scheme.toJson: (scheme: Http.OpenApi.Scheme) → Json
  | Bearer => JObject [("type", JText "http"), ("scheme", JText "bearer")]
  | Basic => JObject [("type", JText "http"), ("scheme", JText "basic")]
  | ApiKey header => JObject [("type", JText "apiKey"), ("name", JText header), ("in", JText "header")]

--| An object with `value` under `key`: in the place of the value there, or
--| after the other entries. What isn't an object becomes one of this entry.
def Http.OpenApi.withField (json: Json) (key: Text) (value: Json): Json := match json with
  | JObject fields =>
    if fields.any (.fst == key) then JObject (fields.map (entry => if entry.fst == key then (key, value) else entry))
    else JObject (fields ++ [(key, value)])
  | _ => JObject [(key, value)]

--| The security scheme called `name` in a document.
def Http.OpenApi.schemeOf (document: Json) (name: Text): Option Json :=
  (document.field "components").flatMap (.field "securitySchemes") |> .flatMap (.field name)

--| What is wrong with a call of [`Http.OpenApi.securedBy`], each in a
--| sentence; empty when it can be made. An operation is wrong if the
--| document hasn't it as [`Http.OpenApi.operations`] writes it, `name` if it
--| has a character that OpenAPI allows in no such name (3.1.0, Components
--| Object) or is another scheme's already, and an `ApiKey`'s header if no
--| header can have that name.
def Http.OpenApi.securityFaults (document: Json) (name: Text) (scheme: Http.OpenApi.Scheme) (operations: List Text):
    List Text :=
  let known := Http.OpenApi.operations document
  let unknown :=
    operations.filter (operation => operation ∉ known)
      |> .map (operation => "the document has no operation ${operation}")
  let badName := [
    if name == ""
      ∨ ¬name.all (char =>
        char.isAsciiAlphanumeric
          ∨ char ∈ ['.', '-', '_']) => "a scheme's name is letters, digits, '.', '-' and '_', and '${name}' isn't"
  ]
  let taken := [
    if (Http.OpenApi.schemeOf document name).any (other =>
      other != scheme.toJson) => "the document has another scheme called ${name}"
  ]
  let badHeader := match scheme with
    | ApiKey header => [if ¬Http.Header.fine header.toAsciiLower "" => "no header is called '${header}'"]
    | Bearer | Basic => []
  unknown ++ badName ++ taken ++ badHeader

--| One operation, under `method` in lower case, that the scheme `name`
--| lets a caller do: `name` among the alternatives of its `security`, and
--| a 401 among its responses, in the order of their statuses, unless it has
--| one.
def Http.OpenApi.secureOperation (name method: Text) (operation: Json): Json :=
  let alternatives := match operation.field "security" with
    | Some (JList before) => before
    | _ => []
  let this := JObject [(name, JList [])]
  let responses := match operation.field "responses" with
    | Some (JObject before) => before
    | _ => []
  let description := "The request has no key to sign it in, or one that is no good."
  let refused :=
    if method == "head" then JObject [("description", JText description)] else Http.OpenApi.refusal description
  let answered := if responses.any (.fst == "401") then responses else (responses ++ [("401", refused)]).sortOn (.fst)
  Http.OpenApi.withField
    (Http.OpenApi.withField operation "security"
      (JList (if this ∈ alternatives then alternatives else alternatives ++ [this])))
    "responses"
    (JObject answered)

--| The document, saying too that a caller needs a key for each of
--| `operations`, and how it is shown. `name` is the document's own word for
--| the scheme:
--|
--|     Http.OpenApi.document "Workshop" "1" routes
--|       |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs", "GET /jobs/{id}"]
--|
--| It adds the scheme under `components.securitySchemes`, and to each
--| operation its `security` and a 401 with the body every refusal has
--| ([`Http.ApiError`]). `document` is one of [`Http.OpenApi.document`]'s.
--|
--| An operation is written as [`Http.OpenApi.operations`] writes it. One the
--| document hasn't, `POST /jbos`, doesn't compile, and the message says
--| which ([`Http.OpenApi.securityFaults`]). For a document or a list known
--| only when the program runs, give the proof that a test of
--| `securityFaults` makes.
--|
--| `GET /jobs/{id}` stands for `HEAD /jobs/{id}` too: the document lists
--| that beside every `GET`, and it is the same route, unless the service has
--| a `Head` route of its own there, which is marked all the same.
--| `HEAD /jobs/{id}` stands for itself alone.
--|
--| Call it again for a second scheme. An operation in both lists takes
--| either key: "Only one of the security requirement objects need to be
--| satisfied to authorize a request" (3.1.0, Operation Object). That one
--| needs both keys can't be said here. Another call with the same name and
--| the same scheme adds its operations to the first's.
--|
--| **This is the program's word.** A handler asks for a token, or doesn't,
--| and its route doesn't know. A test holds the two together, asking each
--| operation without a token: those that answer 401 are
--| [`Http.OpenApi.secured`] of the document (the guide's chapter 14, "Signing
--| in").
def Http.OpenApi.securedBy (document: Json) (name: Text) (scheme: Http.OpenApi.Scheme) (operations: List Text)
    [auto fits: Http.OpenApi.securityFaults document name scheme operations = []]:
    Json :=
  let secureItem := (address: Text) (item: Json) =>
    match item with
      | JObject methods =>
        JObject
          (methods.map ((method, operation) =>
            let listed :=
              "${method.toAsciiUpper} ${address}" ∈ operations ∨ (method == "head" ∧ "GET ${address}" ∈ operations)
            (method, if listed then Http.OpenApi.secureOperation name method operation else operation)))
      | other => other
  let paths := match document.field "paths" with
    | Some (JObject paths) => JObject (paths.map ((address, item) => (address, secureItem address item)))
    | other => other.getOrElse (JObject [])
  let components := (document.field "components").getOrElse (JObject [])
  let schemes := (components.field "securitySchemes").getOrElse (JObject [])
  Http.OpenApi.withField
    (Http.OpenApi.withField document "paths" paths)
    "components"
    (Http.OpenApi.withField components "securitySchemes" (Http.OpenApi.withField schemes name scheme.toJson))

--| Those of a document's operations that say a caller needs a key, as
--| [`Http.OpenApi.operations`] writes them and in its order.
def Http.OpenApi.secured (document: Json): List Text := match document.field "paths" with
  | Some (JObject paths) => paths.flatMap ((address, item) =>
    match item with
      | JObject operations => operations.filterMap ((method, operation) =>
        match operation.field "security" with
          | Some (JList [_, .._]) => Some "${method.toAsciiUpper} ${address}"
          | _ => None)
      | _ => [])
  | _ => []

--| A union that holds itself, for the tests.
def Http.Tests.OpenApi.tree: Described.Shape := SUnion "Tree" "kind" [
  { tag = "Leaf", fields = [] },
  { tag = "Node", fields = [{ name = "label", shape = SText }, { name = "children", shape = SList (SRef "Tree") }] }
]

--| A record with each kind of field, for the tests: optional, optional
--| with a default and an item that may be `null`, free-form, with a
--| default, a map, a union and a bounded number.
def Http.Tests.OpenApi.order: Described.Shape := SRecord "Order" [
  { name = "note", shape = SOption SText },
  { name = "gift", shape = SOption (SOption SBool), default = Some (Described.Data.DCase 0 []) },
  { name = "extra", shape = SOption SAny },
  { name = "count", shape = SNat Digits, default = Some (Described.Data.DNat 1) },
  { name = "prices", shape = SMap SText (SInt Quoted) },
  { name = "tree", shape = Http.Tests.OpenApi.tree },
  { name = "balance", shape = SInt Bounded }
]

--| The operation of `document` at `address` under `method`, in lower case.
def Http.Tests.OpenApi.at (document: Json) (address method: Text): Option Json :=
  (document.field "paths").flatMap (.field address) |> .flatMap (.field method)

--| The statuses an operation lists.
def Http.Tests.OpenApi.statuses (operation: Option Json): List Text := match operation.flatMap (.field "responses") with
  | Some (JObject responses) => responses.map (.fst)
  | _ => []

test "OpenApi: every reference a document writes is defined in it" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.parcelRoutes
  Http.OpenApi.undefined document == []
    ∧ (Http.OpenApi.references document).unique == ["Ask", "ApiError"]
    ∧ Http.OpenApi.undefined
      (JObject [("components", JObject [("schemas", JObject (Http.OpenApi.schemas Http.Tests.OpenApi.order))])])
      == []
    ∧ Http.OpenApi.undefined (JObject [("schema", Http.OpenApi.schema Http.Tests.OpenApi.order)]) == ["Order"]

test "OpenApi: a record's fields, a map, a union by its tag, and a type inside itself" :=
  (JObject (Http.OpenApi.schemas Http.Tests.OpenApi.order)).toText
    == "{\"Order\":{\"type\":\"object\",\"properties\":{\"note\":{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]},\"gift\":{\"anyOf\":[{\"type\":\"array\",\"items\":{\"anyOf\":[{\"type\":\"boolean\"},{\"type\":\"null\"}]},\"minItems\":1,\"maxItems\":1},{\"type\":\"null\"}]},\"extra\":{},\"count\":{\"type\":\"integer\",\"minimum\":0},\"prices\":{\"type\":\"object\",\"additionalProperties\":{\"type\":\"string\",\"pattern\":\"^(0|-?[1-9][0-9]*)$\"}},\"tree\":{\"$ref\":\"#/components/schemas/Tree\"},\"balance\":{\"type\":\"integer\",\"minimum\":-9007199254740991,\"maximum\":9007199254740991}},\"required\":[\"prices\",\"tree\",\"balance\"]},\"Tree\":{\"oneOf\":[{\"type\":\"object\",\"properties\":{\"kind\":{\"const\":\"Leaf\"}},\"required\":[\"kind\"]},{\"type\":\"object\",\"properties\":{\"kind\":{\"const\":\"Node\"},\"label\":{\"type\":\"string\"},\"children\":{\"type\":\"array\",\"items\":{\"$ref\":\"#/components/schemas/Tree\"}}},\"required\":[\"kind\",\"label\",\"children\"]}]}}"

test "OpenApi: a moment and a day are strings with a format" :=
  [Json.shapeOf Instant, Json.shapeOf Date].map (shape => (Http.OpenApi.schema shape).toText)
    == ["{\"type\":\"string\",\"format\":\"date-time\"}", "{\"type\":\"string\",\"format\":\"date\"}"]

test "OpenApi: an option is its item or null, and a list of the one item where the item may be null, as the codec writes it" :=
  [SOption SText, SOption (SOption SText), SOption SAny].map (shape => (Http.OpenApi.schema shape).toText)
    == ["{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]}",
      "{\"anyOf\":[{\"type\":\"array\",\"items\":{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]},\"minItems\":1,\"maxItems\":1},{\"type\":\"null\"}]}",
      "{\"anyOf\":[{\"type\":\"array\",\"items\":{},\"minItems\":1,\"maxItems\":1},{\"type\":\"null\"}]}"]
    ∧ (Json.ofData Described.Scope.empty
      (SOption (SOption SText))
      (Described.Data.DCase 1 [Described.Data.DCase 0 []])).toText
      == "[null]"
    ∧ (Json.ofData Described.Scope.empty (SOption SText) (Described.Data.DCase 1 [Described.Data.DText "a"])).toText
      == "\"a\""

test "OpenApi: the routes at one address are one entry, and a Get route has HEAD beside it" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.parcelRoutes
  Http.OpenApi.operations document
    == ["POST /quotes", "POST /parcels", "GET /parcels", "HEAD /parcels", "GET /parcels/new", "HEAD /parcels/new",
      "GET /parcels/{id}", "HEAD /parcels/{id}", "DELETE /parcels/{id}", "GET /parcels/{id}/events/{seq}",
      "HEAD /parcels/{id}/events/{seq}", "GET /admin/users/{user}/parcels", "HEAD /admin/users/{user}/parcels",
      "POST /admin/parcels/{id}/refund"]
    ∧ ((Http.Tests.OpenApi.at document "/parcels/{id}" "delete").flatMap (.field "operationId"))
      == Some (JText "deleteParcelsById")

test "OpenApi: a Head route of the service's own is listed once, and HEAD's answers have no body" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.heads
  Http.OpenApi.operations document
    == ["GET /parcels/{id}", "HEAD /parcels/{id}", "GET /parcels/new", "HEAD /parcels/new", "POST /parcels/{id}/refund"]
    ∧ ((Http.Tests.OpenApi.at document "/parcels/{id}" "head").flatMap (.field "responses")).map (.toText)
      == Some "{\"500\":{\"description\":\"The service failed: the code internal.\"}}"

test "OpenApi: 400 is listed where a route reads a body or a query, and nowhere else; no answer is guessed" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.parcelRoutes
  [
    ("/quotes", "post"),
    ("/parcels", "get"),
    ("/parcels", "head"),
    ("/parcels/new", "get"),
    ("/parcels/{id}", "delete")
  ].map
    ((address, method) => Http.Tests.OpenApi.statuses (Http.Tests.OpenApi.at document address method))
    == [["400", "500"], ["400", "500"], ["400", "500"], ["500"], ["500"]]

test "OpenApi: a parameter has its hole's schema, also through .as and .refine" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.parcelRoutes
  [("/parcels/{id}", "get"), ("/parcels", "get"), ("/admin/users/{user}/parcels", "get")].map ((address, method) =>
    ((Http.Tests.OpenApi.at document address method).flatMap (.field "parameters")).map (.toText))
    == [
      Some "[{\"name\":\"id\",\"in\":\"path\",\"required\":true,\"schema\":{\"type\":\"integer\",\"minimum\":0}}]",
      Some "[{\"name\":\"status\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"string\"}}]",
      Some "[{\"name\":\"user\",\"in\":\"path\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
    ]
    ∧ ((Http.Tests.OpenApi.at (Http.OpenApi.document "Tools" "1" Http.Tests.toolRoutes) "/tools" "get").flatMap
      (.field "parameters")).map
      (.toText)
      == Some "[{\"name\":\"available\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"boolean\"}}]"
    ∧ ((Http.Tests.OpenApi.at (Http.OpenApi.document "Rota" "1" Http.Tests.rotaRoutes) "/rota/{day}" "get").flatMap
      (.field "parameters")).map
      (.toText)
      == Some
          "[{\"name\":\"day\",\"in\":\"path\",\"required\":true,\"schema\":{\"type\":\"string\",\"format\":\"date\"}},{\"name\":\"from\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"string\",\"format\":\"date-time\"}}]"

test "OpenApi: a type with a spelling is an enum of its words, in a query and in a body" :=
  let words := JList [JText "booked", JText "delivered"]
  let enum := JObject [("type", JText "string"), ("enum", words)]
  ((Http.Tests.OpenApi.at (Http.OpenApi.document "Parcels" "1" Http.Tests.stagedRoutes) "/parcels" "get").flatMap
    (.field "parameters"))
    == Some
      (JList [JObject [("name", JText "stage"), ("in", JText "query"), ("required", JBool False), ("schema", enum)]])
    ∧ Http.OpenApi.schema (Json.shapeOf Http.Tests.Stage [codec := Http.Tests.Stage.spelling.json]) == enum

test "OpenApi: a map says which keys it has, as words or digits, unless they are any text" :=
  let staged: Json.Codec (Map Http.Tests.Stage Bool) := Map.instJsonCodec [key := Http.Tests.Stage.spelling.jsonKey]
  let own: Json.Codec (Map Nat Bool) := Map.instJsonCodec [key := Json.Key.of Nat.toText Json.Key.readNat]
  [staged.described.shape, Json.shapeOf (Map Int Bool), Json.shapeOf (Map Text Bool), own.described.shape].map (shape =>
    (Http.OpenApi.schema shape).toText)
    == ["{\"type\":\"object\",\"propertyNames\":{\"type\":\"string\",\"enum\":[\"booked\",\"delivered\"]},\"additionalProperties\":{\"type\":\"boolean\"}}",
      "{\"type\":\"object\",\"propertyNames\":{\"type\":\"string\",\"pattern\":\"^(0|-?[1-9][0-9]*)$\"},\"additionalProperties\":{\"type\":\"boolean\"}}",
      "{\"type\":\"object\",\"additionalProperties\":{\"type\":\"boolean\"}}",
      "{\"type\":\"object\",\"additionalProperties\":{\"type\":\"boolean\"}}"]

--| A key type of a service's own that wraps a number.
type Http.Tests.OpenApi.ToolId = { value: Nat }

test "OpenApi: a map keyed by a type that wraps another key says the keys underneath" :=
  let tool: Json.Key Http.Tests.OpenApi.ToolId := Json.Key.via (.value) (value => Ok { value })
  let stage: Json.Key Http.Tests.Stage := Json.Key.via [inner := Http.Tests.Stage.spelling.jsonKey] (stage => stage) Ok
  let tools: Json.Codec (Map Http.Tests.OpenApi.ToolId Bool) := Map.instJsonCodec [key := tool]
  let stages: Json.Codec (Map Http.Tests.Stage Bool) := Map.instJsonCodec [key := stage]
  let keys := (shape: Described.Shape) => ((Http.OpenApi.schema shape).field "propertyNames").map (.toText)
  keys tools.described.shape == Some "{\"type\":\"string\",\"pattern\":\"^(0|[1-9][0-9]*)$\"}"
    ∧ keys stages.described.shape == Some "{\"type\":\"string\",\"enum\":[\"booked\",\"delivered\"]}"
    ∧ tool.toText { value = 7 } == "7"
    ∧ (tool.fromText "7").map (.value) == Ok 7
    ∧ (tool.fromText "07").isErr

--| Two types called `Ask` with different contents, each holding itself.
def Http.Tests.OpenApi.askByPost: Described.Shape :=
  SRecord "Ask" [{ name = "postcode", shape = SText }, { name = "next", shape = SOption (SRef "Ask") }]

def Http.Tests.OpenApi.askByWeight: Described.Shape :=
  SRecord "Ask" [{ name = "grams", shape = SNat Digits }, { name = "parts", shape = SList (SRef "Ask") }]

--| A route that takes `Post` at `/name` with a body of this shape.
def Http.Tests.OpenApi.taking (name: Text) (shape: Described.Shape): Http.Route e := { Http.Route.fixed Http.Method.Post
  ({ segments = [name] }: Http.FixedPath)
  (() => Http.noContent) |
  body = Some shape
}

--| Bodies with both `Ask`s, one of them twice and both inside a third
--| type, and a type of the service's own called `ApiError`.
def Http.Tests.OpenApi.clashing: Http.Routes e := [
  Http.Tests.OpenApi.taking "posted" Http.Tests.OpenApi.askByPost,
  Http.Tests.OpenApi.taking "weighed" Http.Tests.OpenApi.askByWeight,
  Http.Tests.OpenApi.taking "batches"
    (SRecord "Batch" [
      { name = "asks", shape = SList Http.Tests.OpenApi.askByWeight },
      { name = "first", shape = Http.Tests.OpenApi.askByPost }
    ]),
  Http.Tests.OpenApi.taking "again" Http.Tests.OpenApi.askByPost,
  Http.Tests.OpenApi.taking "errors" (SRecord "ApiError" [{ name = "reason", shape = SText }])
]

--| Two types that hold each other, as a body of each describes them: the
--| other type is inside, and refers back.
def Http.Tests.OpenApi.folder (files: Described.Shape): Described.Shape :=
  SRecord "Folder" [{ name = "title", shape = SText }, { name = "files", shape = SList files }]

def Http.Tests.OpenApi.file (parent: Described.Shape): Described.Shape :=
  SRecord "File" [{ name = "size", shape = SNat Digits }, { name = "parent", shape = SOption parent }]

--| Routes that differ only in their holes: two that take `Get`, tried in
--| order, one that takes `Delete`, and under `Post` one with a body and
--| one without.
def Http.Tests.OpenApi.alike: Http.Routes e := [
  Http.Route.on Http.Method.Get (Http.Path.from "a" |> .hole (Http.Hole.nat "id")) (id => Http.ok "number ${id}"),
  Http.Route.on Http.Method.Delete (Http.Path.from "a" |> .hole (Http.Hole.text "name")) (_ => Http.noContent),
  Http.Route.on Http.Method.Get (Http.Path.from "a" |> .hole (Http.Hole.text "name")) (name => Http.ok name),
  { Http.Route.on Http.Method.Post (Http.Path.from "a" |> .hole (Http.Hole.nat "number")) (_ => Http.noContent) |
    body = Some Http.Tests.OpenApi.askByPost
  },
  Http.Route.on Http.Method.Post (Http.Path.from "a" |> .hole (Http.Hole.text "slug")) (_ => Http.noContent)
]

--| The entry of `document` under `components` called `name`, as text.
def Http.Tests.OpenApi.entry (document: Json) (name: Text): Option Text :=
  (document.field "components").flatMap (.field "schemas") |> .flatMap (.field name) |> .map (.toText)

test "OpenApi: two types of one name and different contents have an entry each, and every reference follows" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.OpenApi.clashing
  let body := (name: Text) =>
    (Http.Tests.OpenApi.at document "/${name}" "post").flatMap (.field "requestBody") |> .map Http.OpenApi.references
  Http.OpenApi.undefined document == []
    ∧ ["posted", "weighed", "batches", "again", "errors"].map body
      == [Some ["Ask"], Some ["Ask2"], Some ["Batch"], Some ["Ask"], Some ["ApiError2"]]
    ∧ Http.Tests.OpenApi.entry document "Ask"
      == Some
          "{\"type\":\"object\",\"properties\":{\"postcode\":{\"type\":\"string\"},\"next\":{\"anyOf\":[{\"$ref\":\"#/components/schemas/Ask\"},{\"type\":\"null\"}]}},\"required\":[\"postcode\"]}"
    ∧ Http.Tests.OpenApi.entry document "Ask2"
      == Some
          "{\"type\":\"object\",\"properties\":{\"grams\":{\"type\":\"integer\",\"minimum\":0},\"parts\":{\"type\":\"array\",\"items\":{\"$ref\":\"#/components/schemas/Ask2\"}}},\"required\":[\"grams\",\"parts\"]}"
    ∧ Http.Tests.OpenApi.entry document "Batch"
      == Some
          "{\"type\":\"object\",\"properties\":{\"asks\":{\"type\":\"array\",\"items\":{\"$ref\":\"#/components/schemas/Ask2\"}},\"first\":{\"$ref\":\"#/components/schemas/Ask\"}},\"required\":[\"asks\",\"first\"]}"
    ∧ Http.Tests.OpenApi.entry document "ApiError2"
      == Some "{\"type\":\"object\",\"properties\":{\"reason\":{\"type\":\"string\"}},\"required\":[\"reason\"]}"
    ∧ Http.Tests.OpenApi.entry document "ApiError" == Some Http.OpenApi.apiError.toText

test "OpenApi: two types that hold each other have an entry each, however many bodies hold them" :=
  let folder := Http.Tests.OpenApi.folder (Http.Tests.OpenApi.file (SRef "Folder"))
  let file := Http.Tests.OpenApi.file (Http.Tests.OpenApi.folder (SRef "File"))
  let disk := SRecord "Disk" [{ name = "top", shape = folder }, { name = "last", shape = file }]
  let routes := [
    Http.Tests.OpenApi.taking "folders" folder,
    Http.Tests.OpenApi.taking "files" file,
    Http.Tests.OpenApi.taking "disks" disk
  ]
  let document := Http.OpenApi.document "Files" "1" routes
  (Http.OpenApi.schemasOf [folder, file, disk]).map (.fst) == ["Folder", "File", "Disk"]
    ∧ Http.OpenApi.renamed routes == []
    ∧ Http.OpenApi.undefined document == []
    ∧ Http.Tests.OpenApi.entry document "File"
      == Some
          "{\"type\":\"object\",\"properties\":{\"size\":{\"type\":\"integer\",\"minimum\":0},\"parent\":{\"anyOf\":[{\"$ref\":\"#/components/schemas/Folder\"},{\"type\":\"null\"}]}},\"required\":[\"size\"]}"

test "OpenApi: types of one name that differ only in what they refer to stay apart" :=
  let holding := (shape: Described.Shape) => SRecord "Box" [{ name = "ask", shape }]
  let document := Http.OpenApi.document "Boxes" "1" [
    Http.Tests.OpenApi.taking "a" (holding Http.Tests.OpenApi.askByPost),
    Http.Tests.OpenApi.taking "b" (holding Http.Tests.OpenApi.askByWeight)
  ]
  (Http.OpenApi.schemasOf [holding Http.Tests.OpenApi.askByPost, holding Http.Tests.OpenApi.askByWeight]).map (.fst)
    == ["Box", "Ask", "Box2", "Ask2"]
    ∧ Http.Tests.OpenApi.entry document "Box2"
      == Some
          "{\"type\":\"object\",\"properties\":{\"ask\":{\"$ref\":\"#/components/schemas/Ask2\"}},\"required\":[\"ask\"]}"

test "OpenApi: the types under another name are listed, and a number no type has is chosen" :=
  Http.OpenApi.renamed Http.Tests.OpenApi.clashing == [("Ask", "Ask2"), ("ApiError", "ApiError2")]
    ∧ Http.OpenApi.renamed Http.Tests.parcelRoutes == []
    ∧ (Http.OpenApi.schemasOf [
      Http.Tests.OpenApi.askByPost,
      Http.Tests.OpenApi.askByWeight,
      SRecord "Ask2" [],
      Http.Tests.OpenApi.askByPost
    ]).map
      (.fst)
      == ["Ask", "Ask3", "Ask2"]

test "OpenApi: routes that differ only in their holes are one path, with the first one's names" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.OpenApi.alike
  let parameters := (method: Text) =>
    (Http.Tests.OpenApi.at document "/a/{id}" method).flatMap (.field "parameters") |> .map (.toText)
  Http.OpenApi.operations document == ["GET /a/{id}", "HEAD /a/{id}", "DELETE /a/{id}", "POST /a/{id}"]
    ∧ parameters "delete"
      == Some "[{\"name\":\"id\",\"in\":\"path\",\"required\":true,\"schema\":{\"type\":\"string\"}}]"
    ∧ ((Http.Tests.OpenApi.at document "/a/{id}" "delete").flatMap (.field "operationId")) == Some (JText "deleteAById")

test "OpenApi: routes of one path and one method are one operation, which takes what any of them takes" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.OpenApi.alike
  let either :=
    "[{\"name\":\"id\",\"in\":\"path\",\"required\":true,\"schema\":{\"anyOf\":[{\"type\":\"integer\",\"minimum\":0},{\"type\":\"string\"}]}}]"
  ["get", "head", "post"].map (method =>
    (Http.Tests.OpenApi.at document "/a/{id}" method).flatMap (.field "parameters") |> .map (.toText))
    == [Some either, Some either, Some either]
    ∧ ((Http.Tests.OpenApi.at document "/a/{id}" "post").flatMap (.field "requestBody")).map (.toText)
      == Some
          "{\"required\":false,\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/Ask\"}}}}"

--| Addresses whose names differ only in characters an operation's name
--| leaves out, and one whose own name is another's with a number.
def Http.Tests.OpenApi.sameNames: Http.Routes e := ["a-b", "ab", "ab2", "a.b"].map (name =>
  Http.Route.fixed Http.Method.Get ({ segments = [name] }: Http.FixedPath) (() => Http.noContent))

test "OpenApi: no two operations have one id, and an id that was unique is kept" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.OpenApi.sameNames
  ["/a-b", "/ab", "/ab2", "/a.b"].flatMap (address =>
    ["get", "head"].filterMap (method =>
      (Http.Tests.OpenApi.at document address method).flatMap (.field "operationId")))
    == ["getAb", "headAb", "getAb3", "headAb3", "getAb2", "headAb2", "getAb4", "headAb4"].map JText

--| Two routes at `/jobs`, for the tests of security: anybody may read, and
--| writing needs a token.
def Http.Tests.OpenApi.jobs: Http.Routes e := [
  Http.Route.fixed Http.Method.Get (Http.Path.from "jobs") (() => Http.noContent),
  Http.Tests.OpenApi.taking "jobs" (SRecord "NewJob" [{ name = "bike", shape = SText }])
]

test "OpenApi: a parameter given several times is an array, and an answer that isn't JSON says its content type" :=
  let document := Http.OpenApi.document "Parcels" "1" [
    Http.Route.on Http.Method.Get Http.Tests.Paths.stages (_ => Http.okText "text/csv; charset=utf-8" "a\r\n")
      |> .answers "text/csv; charset=utf-8"
  ]
  let part := (method key: Text) =>
    (Http.Tests.OpenApi.at document "/parcels" method).flatMap (.field key) |> .map (.toText)
  let answer := (method: Text) =>
    (Http.Tests.OpenApi.at document "/parcels" method).flatMap (.field "responses")
      |> .flatMap (.field "200")
      |> .map (.toText)
  part "get" "parameters"
    == Some
        "[{\"name\":\"stage\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"array\",\"items\":{\"type\":\"string\",\"enum\":[\"booked\",\"delivered\"]}}},{\"name\":\"limit\",\"in\":\"query\",\"required\":false,\"schema\":{\"type\":\"integer\",\"minimum\":0}}]"
    ∧ answer "get"
      == Some
          "{\"description\":\"The answer.\",\"content\":{\"text/csv; charset=utf-8\":{\"schema\":{\"type\":\"string\"}}}}"
    ∧ answer "head" == Some "{\"description\":\"The answer.\"}"

test "OpenApi: an answer of bytes says its content type and no schema" :=
  let document := Http.OpenApi.document "Parcels" "1" [
    Http.Route.fixed Http.Method.Get (Http.Path.from "label") (() => Http.okBytes "image/png" Bytes.empty)
      |> .answersBytes "image/png"
  ]
  let answer := (method: Text) =>
    (Http.Tests.OpenApi.at document "/label" method).flatMap (.field "responses")
      |> .flatMap (.field "200")
      |> .map (.toText)
  answer "get" == Some "{\"description\":\"The answer.\",\"content\":{\"image/png\":{}}}"
    ∧ answer "head" == Some "{\"description\":\"The answer.\"}"

test "OpenApi: a document that says which operation needs a token, whole" :=
  let document :=
    Http.OpenApi.document "Workshop" "1" Http.Tests.OpenApi.jobs |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs"]
  document.toText
    == "{\"openapi\":\"3.1.0\",\"info\":{\"title\":\"Workshop\",\"version\":\"1\"},\"paths\":{\"/jobs\":{\"get\":{\"operationId\":\"getJobs\",\"responses\":{\"500\":{\"description\":\"The service failed: the code internal.\",\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/ApiError\"}}}}}},\"head\":{\"operationId\":\"headJobs\",\"responses\":{\"500\":{\"description\":\"The service failed: the code internal.\"}}},\"post\":{\"operationId\":\"postJobs\",\"requestBody\":{\"required\":true,\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/NewJob\"}}}},\"responses\":{\"400\":{\"description\":\"The body or the query doesn't read: the codes bad_body and bad_query.\",\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/ApiError\"}}}},\"401\":{\"description\":\"The request has no key to sign it in, or one that is no good.\",\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/ApiError\"}}}},\"500\":{\"description\":\"The service failed: the code internal.\",\"content\":{\"application/json\":{\"schema\":{\"$ref\":\"#/components/schemas/ApiError\"}}}}},\"security\":[{\"token\":[]}]}}},\"components\":{\"schemas\":{\"ApiError\":{\"type\":\"object\",\"properties\":{\"code\":{\"type\":\"string\"},\"message\":{\"type\":\"string\"},\"details\":{}},\"required\":[\"code\",\"message\"]},\"NewJob\":{\"type\":\"object\",\"properties\":{\"bike\":{\"type\":\"string\"}},\"required\":[\"bike\"]}},\"securitySchemes\":{\"token\":{\"type\":\"http\",\"scheme\":\"bearer\"}}}}"

test "OpenApi: a listed GET stands for the HEAD beside it, a listed HEAD for itself, and nothing else changes" :=
  let plain := Http.OpenApi.document "Parcels" "1" Http.Tests.parcelRoutes
  let got := plain |> Http.OpenApi.securedBy "token" Bearer ["GET /parcels/{id}", "POST /quotes"]
  let headed := plain |> Http.OpenApi.securedBy "token" Bearer ["HEAD /parcels/{id}"]
  Http.OpenApi.secured got == ["POST /quotes", "GET /parcels/{id}", "HEAD /parcels/{id}"]
    ∧ Http.OpenApi.secured headed == ["HEAD /parcels/{id}"]
    ∧ Http.OpenApi.secured plain == []
    ∧ [got, headed].all (document => Http.OpenApi.operations document == Http.OpenApi.operations plain)
    ∧ Http.Tests.OpenApi.at got "/parcels/{id}" "delete" == Http.Tests.OpenApi.at plain "/parcels/{id}" "delete"
    ∧ Http.Tests.OpenApi.statuses (Http.Tests.OpenApi.at got "/quotes" "post") == ["400", "401", "500"]
    ∧ ((Http.Tests.OpenApi.at got "/parcels/{id}" "head").flatMap (.field "responses")
      |> .flatMap (.field "401")
      |> .map (.toText))
      == Some "{\"description\":\"The request has no key to sign it in, or one that is no good.\"}"

test "OpenApi: an operation in the lists of two schemes takes either, and a scheme named again adds to its list" :=
  let document :=
    Http.OpenApi.document "Workshop" "1" Http.Tests.OpenApi.jobs
      |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs"]
      |> Http.OpenApi.securedBy "robot" (ApiKey "x-api-key") ["POST /jobs"]
      |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs", "GET /jobs"]
  let security := (method: Text) =>
    (Http.Tests.OpenApi.at document "/jobs" method).flatMap (.field "security") |> .map (.toText)
  ["post", "get", "head"].map security
    == [Some "[{\"token\":[]},{\"robot\":[]}]", Some "[{\"token\":[]}]", Some "[{\"token\":[]}]"]
    ∧ ((document.field "components").flatMap (.field "securitySchemes")).map (.toText)
      == Some
          "{\"token\":{\"type\":\"http\",\"scheme\":\"bearer\"},\"robot\":{\"type\":\"apiKey\",\"name\":\"x-api-key\",\"in\":\"header\"}}"

test "OpenApi: HTTP Basic is a scheme" :=
  let document :=
    Http.OpenApi.document "Workshop" "1" Http.Tests.OpenApi.jobs |> Http.OpenApi.securedBy "staff" Basic ["POST /jobs"]
  (Http.OpenApi.schemeOf document "staff").map (.toText) == Some "{\"type\":\"http\",\"scheme\":\"basic\"}"
    ∧ Http.OpenApi.secured document == ["POST /jobs"]

test "OpenApi: what can't be said of a document is told, each in a sentence" :=
  let document :=
    Http.OpenApi.document "Workshop" "1" Http.Tests.OpenApi.jobs |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs"]
  Http.OpenApi.securityFaults document "token" Bearer ["POST /jobs", "HEAD /jobs"] == []
    ∧ Http.OpenApi.securityFaults document "token" (ApiKey "x key") ["POST /jbos", "post /jobs"]
      == ["the document has no operation POST /jbos", "the document has no operation post /jobs",
        "the document has another scheme called token", "no header is called 'x key'"]
    ∧ Http.OpenApi.securityFaults document "my token" Bearer []
      == ["a scheme's name is letters, digits, '.', '-' and '_', and 'my token' isn't"]

test "OpenApi: a list known only when the program runs is taken with the proof of its test" :=
  let secure := (document: Json) (operations: List Text) =>
    if fits: Http.OpenApi.securityFaults document "token" Bearer operations = [] then
      Some (Http.OpenApi.secured (Http.OpenApi.securedBy document "token" Bearer operations [fits := fits]))
    else None
  [["POST /jobs"], ["POST /jbos"]].map (secure (Http.OpenApi.document "Workshop" "1" Http.Tests.OpenApi.jobs))
    == [Some ["POST /jobs"], None]

test "OpenApi: a form is a body of its own content type, beside a JSON one at the same address" :=
  let refunds := Http.Path.from "refunds"
  let routes: Http.Routes _ := [
    Http.Route.on Http.Method.Post (refunds |> .form) (_ => Http.noContent),
    Http.Route.on Http.Method.Put (refunds |> .form) (_ => Http.noContent),
    Http.Route.on Http.Method.Put (refunds |> .body Text) (_ => Http.noContent)
  ]
  let document := Http.OpenApi.document "Refunds" "1" routes
  let body := (method: Text) =>
    ((Http.Tests.OpenApi.at document "/refunds" method).flatMap (.field "requestBody")).map (.toText)
  let form :=
    "\"application/x-www-form-urlencoded\":{\"schema\":{\"type\":\"object\",\"additionalProperties\":{\"type\":\"string\"}}}"
  body "post" == Some "{\"required\":true,\"content\":{${form}}}"
    ∧ body "put"
      == Some "{\"required\":true,\"content\":{\"application/json\":{\"schema\":{\"type\":\"string\"}},${form}}}"
