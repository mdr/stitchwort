import Http.Method (Head)
import Http.Segment (Fixed, Typed)
import Described.Shape (
  SNat,
  SInt,
  SText,
  SFormatted,
  SWords,
  SBool,
  SList,
  SOption,
  SNotNull,
  SMap,
  SRecord,
  SUnion,
  SRef,
  SAny
)
import Described.Written (Bounded, Digits, Quoted)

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
--|   `date-time`);
--| - each request body's schema, from its type's JSON shape, under
--|   `components`: a record is an object, a union one object for each
--|   constructor told apart by its tag, a `SafeNat` a whole number up to
--|   9007199254740991, an `Instant` a string whose `format` is `date-time`
--|   and a `Date` one whose `format` is `date`;
--| - the refusals the library itself gives: 400 where a route reads a body
--|   or a query, and 500 for a handler that fails, both with the body every
--|   refusal has ([`Http.ApiError`]).
--|
--| It doesn't say what a handler answers, or which refusals a handler
--| gives: a handler gives an [`Http.Response`], whose type has forgotten
--| what was written into it, so those are left out rather than guessed.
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

--| The schema of a whole number written as `written` says; `signed` for an
--| `Int`.
def Http.OpenApi.whole (written: Described.Written) (signed: Bool): Json := match written with
  | Quoted => JObject [
    ("type", JText "string"),
    ("pattern", JText (if signed then "^(0|-?[1-9][0-9]*)$" else "^(0|[1-9][0-9]*)$"))
  ]
  | Digits => JObject ([("type", JText "integer")] ++ (if signed then [] else [("minimum", Json.nat 0)]))
  | Bounded => JObject [
    ("type", JText "integer"),
    ("minimum", if signed then Json.int (-9007199254740991) else Json.nat 0),
    ("maximum", Json.nat 9007199254740991)
  ]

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
  | _ => ""

--| The names a shape refers to (`SRef`) that aren't among `bound` or the
--| types inside the shape itself, repeats and all.
def Http.OpenApi.free (bound: List Text): (shape: Described.Shape) → List Text
  | SRef name => [if name ∉ bound => name]
  | SList item => Http.OpenApi.free bound item
  | SOption item => Http.OpenApi.free bound item
  | SNotNull item => Http.OpenApi.free bound item
  | SMap _ item => Http.OpenApi.free bound item
  | SRecord name fields => Http.OpenApi.freeOfFields [name, ..bound] fields
  | SUnion name _ alts => Http.OpenApi.freeOfAlts [name, ..bound] alts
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
  | SList item => Http.OpenApi.types within item
  | SOption item => Http.OpenApi.types within item
  | SNotNull item => Http.OpenApi.types within item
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

--| The schema of the JSON a shape is written as, where the shape is used:
--| a record or a union is a reference to its entry under `components`
--| ([`Http.OpenApi.entries`]), by its name in `scope`. An option is its
--| item or `null`; one whose item may itself be `null` is a list of the
--| one item, or `null`, as [`Json.Codec`] writes it. A map says what its
--| keys are, unless they are any text.
def Http.OpenApi.schemaIn (scope: Http.OpenApi.Scope): (shape: Described.Shape) → Json
  | SNat written => Http.OpenApi.whole written False
  | SInt written => Http.OpenApi.whole written True
  | SText => JObject [("type", JText "string")]
  | SFormatted format => JObject [("type", JText "string"), ("format", JText format)]
  | SWords words => JObject [("type", JText "string"), ("enum", JList (words.map JText))]
  | SBool => JObject [("type", JText "boolean")]
  | SList item => JObject [("type", JText "array"), ("items", Http.OpenApi.schemaIn scope item)]
  | SOption item =>
    let schema := Http.OpenApi.schemaIn scope item
    Http.OpenApi.orNull (if Json.nullable item then Http.OpenApi.onlyItem schema else schema)
  | SNotNull (SOption item) =>
    let schema := Http.OpenApi.schemaIn scope item
    if Json.nullable item then Http.OpenApi.onlyItem schema else schema
  | SNotNull item => Http.OpenApi.schemaIn scope item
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
--| which it is.
def Http.OpenApi.alts (scope: Http.OpenApi.Scope) (tag: Text) (alts: List Described.Alt): List Json :=
  alts.map (alt => Http.OpenApi.object scope alt.fields [(tag, JObject [("const", JText alt.tag)])] [JText tag])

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
  | SMap _ item => Http.OpenApi.entries scope item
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
--| its body, and the library's own refusals, under the name `id`. Where
--| the routes differ, it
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
  let bodies := alike.filterMap (.body)
  let body :=
    if bodies.isEmpty then []
    else
      [
        (
          "requestBody",
          JObject [
            ("required", JBool (alike.all (.body.isSome))),
            (
              "content",
              JObject [
                (
                  "application/json",
                  JObject [("schema", Http.OpenApi.anyOf (bodies.map (Http.OpenApi.schemaIn scope)))]
                )
              ]
            )
          ]
        )
      ]
  let said := (description: Text) =>
    if method.name == "HEAD" then JObject [("description", JText description)] else Http.OpenApi.refusal description
  let unread :=
    if ¬bodies.isEmpty ∨ ¬queries.isEmpty then
      [("400", said "The body or the query doesn't read: the codes bad_body and bad_query.")]
    else []
  JObject
    ([("operationId", JText id)]
      ++ (if parameters.isEmpty then [] else [("parameters", JList parameters)])
      ++ body
      ++ [("responses", JObject (unread ++ [("500", said "The service failed: the code internal.")]))])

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

--| An OpenAPI 3.1 document for `routes`, as JSON: `.toText` writes it.
--| `title` and `version` are the service's own, which the document must
--| have. Routes that differ only in their holes are one entry of `paths`,
--| in the order the paths first appear, and those of them that take one
--| method are one operation. An operation's id is its
--| [`Http.OpenApi.name`], with a number after it where an earlier
--| operation has that name (`/a-b` and `/ab` under `Get` are `getAb` and
--| `getAb2`). The file doc says what is in it and what isn't.
def Http.OpenApi.document (title version: Text) (routes: Http.Routes e): Json :=
  let bodies := routes.filterMap (.body)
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

--| The types of `routes`' bodies whose name in the document isn't their
--| own, each with the name it has there: `[("Ask", "Ask2")]`. Empty
--| unless two types of one short name differ, or one is called
--| `ApiError`; a service that wants every name its own tests for that.
def Http.OpenApi.renamed (routes: Http.Routes e): List (Text, Text) :=
  (Http.OpenApi.scopeOf (routes.filterMap (.body))).names.filterMap (named =>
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

--| Two types called `Ask` with different contents, each holding itself.
def Http.Tests.OpenApi.askByPost: Described.Shape :=
  SRecord "Ask" [{ name = "postcode", shape = SText }, { name = "next", shape = SOption (SRef "Ask") }]

def Http.Tests.OpenApi.askByWeight: Described.Shape :=
  SRecord "Ask" [{ name = "grams", shape = SNat Digits }, { name = "parts", shape = SList (SRef "Ask") }]

--| A route that takes `Post` at `/name` with a body of this shape.
def Http.Tests.OpenApi.taking (name: Text) (shape: Described.Shape): Http.Route e :=
  { Http.Route.fixed Http.Method.Post (Http.Path.from name) (() => Http.noContent) | body = Some shape }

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
  Http.Route.fixed Http.Method.Get (Http.Path.from name) (() => Http.noContent))

test "OpenApi: no two operations have one id, and an id that was unique is kept" :=
  let document := Http.OpenApi.document "Parcels" "1" Http.Tests.OpenApi.sameNames
  ["/a-b", "/ab", "/ab2", "/a.b"].flatMap (address =>
    ["get", "head"].filterMap (method =>
      (Http.Tests.OpenApi.at document address method).flatMap (.field "operationId")))
    == ["getAb", "headAb", "getAb3", "headAb3", "getAb2", "headAb2", "getAb4", "headAb4"].map JText
