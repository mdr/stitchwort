import Http.Method (Head)
import Http.Segment (Fixed, Typed)
import Described.Shape (SNat, SInt, SText, SBool, SList, SOption, SMap, SRecord, SUnion, SRef, SAny)
import Described.Written (Bounded, Digits, Quoted)

--| A description of a service for other tools, from its routes: an
--| OpenAPI 3.1 document (https://spec.openapis.org/oas/v3.1.0.html), which
--| documentation pages and client generators read.
--|
--|   import Std (Http)
--|
--|   def described: Json := Http.OpenApi.document "Quotes" "1" routes
--|
--|   test "what the service takes" :=
--|     Http.OpenApi.operations described == ["POST /quotes", "GET /zones/{id}", "HEAD /zones/{id}"]
--|       ∧ Http.OpenApi.undefined described == []
--|
--| `described.toText` is the document, for a file or for a route of the
--| service's own; nothing serves it unless the service says so.
--|
--| The document says what the routes themselves know:
--|
--| - each address and method, with `HEAD` beside every `GET`, which a `Get`
--|   route answers too;
--| - each path and query parameter, with the schema of its hole
--|   (`Hole.nat` is a whole number from 0, `Hole.text` a string);
--| - each request body's schema, from its type's JSON shape, under
--|   `components`: a record is an object, a union one object for each
--|   constructor told apart by its tag, a `SafeNat` a whole number up to
--|   9007199254740991;
--| - the refusals the library itself gives: 400 where a route reads a body
--|   or a query, and 500 for a handler that fails, both with the body every
--|   refusal has ([`Http.ApiError`]).
--|
--| It doesn't say what a handler answers, or which refusals a handler
--| gives: a handler gives an [`Http.Response`], whose type has forgotten
--| what was written into it, so those are left out rather than guessed.
--|
--| Two types with one name (`Ask` in two namespaces, or a type of the
--| service's called `ApiError`) share an entry under `components`, the
--| first one's: give them different names.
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

--| The schema of the JSON a shape is written as, where the shape is used:
--| a record or a union is a reference to its entry under `components`
--| ([`Http.OpenApi.schemas`]). An option is its item or `null`; one whose
--| item may itself be `null` is a list of the one item, or `null`, as
--| [`Json.Codec`] writes it.
def Http.OpenApi.schema: (shape: Described.Shape) → Json
  | SNat written => Http.OpenApi.whole written False
  | SInt written => Http.OpenApi.whole written True
  | SText => JObject [("type", JText "string")]
  | SBool => JObject [("type", JText "boolean")]
  | SList item => JObject [("type", JText "array"), ("items", Http.OpenApi.schema item)]
  | SOption item =>
    if Json.nullable item then
      Http.OpenApi.orNull
        (JObject [
          ("type", JText "array"),
          ("items", Http.OpenApi.schema item),
          ("minItems", Json.nat 1),
          ("maxItems", Json.nat 1)
        ])
    else Http.OpenApi.orNull (Http.OpenApi.schema item)
  | SMap item => JObject [("type", JText "object"), ("additionalProperties", Http.OpenApi.schema item)]
  | SRecord name _ => Http.OpenApi.ref name
  | SUnion name _ _ => Http.OpenApi.ref name
  | SRef name => Http.OpenApi.ref name
  | SAny => JObject []

--| The schema of each field under its key. An optional field may be left
--| out or `null`; one with a default, whose missing key means the default,
--| is written as an option outside a record is.
def Http.OpenApi.properties: (fields: List Described.Field) → List (Text, Json)
  | [] => []
  | [{ name, shape = SOption item, default }, ..rest] =>
    let field: Described.Field := { name, shape = SOption item, default }
    let schema :=
      if Json.boxed field then Http.OpenApi.schema (SOption item) else Http.OpenApi.orNull (Http.OpenApi.schema item)
    [(name, schema), ..Http.OpenApi.properties rest]
  | [{ name, shape, default = _ }, ..rest] => [(name, Http.OpenApi.schema shape), ..Http.OpenApi.properties rest]

--| The keys that must be there: of the fields that aren't optional and
--| have no default.
def Http.OpenApi.required: (fields: List Described.Field) → List Json
  | [] => []
  | [{ name = _, shape = SOption _, default = _ }, ..rest] => Http.OpenApi.required rest
  | [{ name, shape = _, default = None }, ..rest] => [JText name, ..Http.OpenApi.required rest]
  | [_, ..rest] => Http.OpenApi.required rest

--| An object with these fields, after the entries `first` (a union's tag),
--| whose keys `tagged` must be there too.
def Http.OpenApi.object (fields: List Described.Field) (first: List (Text, Json)) (tagged: List Json): Json := JObject [
  ("type", JText "object"),
  ("properties", JObject (first ++ Http.OpenApi.properties fields)),
  ("required", JList (tagged ++ Http.OpenApi.required fields))
]

--| One object for each constructor: its fields, and the tag that says
--| which it is.
def Http.OpenApi.alts (tag: Text) (alts: List Described.Alt): List Json :=
  alts.map (alt => Http.OpenApi.object alt.fields [(tag, JObject [("const", JText alt.tag)])] [JText tag])

--| The entries under `components` for a shape: one for each record and
--| union in it, by name, outermost first. A type inside itself (`SRef`)
--| adds nothing: its entry is the one it is inside.
def Http.OpenApi.schemas: (shape: Described.Shape) → List (Text, Json)
  | SRecord name fields => [(name, Http.OpenApi.object fields [] []), ..Http.OpenApi.schemasOfFields fields]
  | SUnion name tag alts =>
    [(name, JObject [("oneOf", JList (Http.OpenApi.alts tag alts))]), ..Http.OpenApi.schemasOfAlts alts]
  | SList item => Http.OpenApi.schemas item
  | SOption item => Http.OpenApi.schemas item
  | SMap item => Http.OpenApi.schemas item
  | _ => []

def Http.OpenApi.schemasOfFields: (fields: List Described.Field) → List (Text, Json)
  | [] => []
  | [{ name = _, shape, default = _ }, ..rest] => Http.OpenApi.schemas shape ++ Http.OpenApi.schemasOfFields rest

def Http.OpenApi.schemasOfAlts: (alts: List Described.Alt) → List (Text, Json)
  | [] => []
  | [{ tag = _, fields }, ..rest] => Http.OpenApi.schemasOfFields fields ++ Http.OpenApi.schemasOfAlts rest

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

--| One parameter, `place` being `path` or `query`.
def Http.OpenApi.parameter (place: Text) (required: Bool) (name: Text) (shape: Described.Shape): Json := JObject [
  ("name", JText name),
  ("in", JText place),
  ("required", JBool required),
  ("schema", Http.OpenApi.schema shape)
]

def Http.OpenApi.pathParameters: (segments: List Http.Segment) → List Json
  | [] => []
  | [Fixed _, ..rest] => Http.OpenApi.pathParameters rest
  | [Typed name _ _ _ shape, ..rest] =>
    [Http.OpenApi.parameter "path" True name shape, ..Http.OpenApi.pathParameters rest]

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

--| What is known of a route under `method`: its parameters, its body, and
--| the library's own refusals. `HEAD` is the `Get` route's without a body
--| in the answers.
def Http.OpenApi.operation (method: Http.Method) (route: Http.Route e): Json :=
  let parameters :=
    Http.OpenApi.pathParameters route.shape
      ++ route.query.map (hole => Http.OpenApi.parameter "query" False hole.name hole.shape)
  let body := match route.body with
    | Some shape => [
      (
        "requestBody",
        JObject [
          ("required", JBool True),
          ("content", JObject [("application/json", JObject [("schema", Http.OpenApi.schema shape)])])
        ]
      )
    ]
    | None => []
  let said := (description: Text) =>
    if method.name == "HEAD" then JObject [("description", JText description)] else Http.OpenApi.refusal description
  let unread :=
    if route.body.isSome ∨ ¬route.query.isEmpty then
      [("400", said "The body or the query doesn't read: the codes bad_body and bad_query.")]
    else []
  JObject
    ([("operationId", JText (Http.OpenApi.name method route))]
      ++ (if parameters.isEmpty then [] else [("parameters", JList parameters)])
      ++ body
      ++ [("responses", JObject (unread ++ [("500", said "The service failed: the code internal.")]))])

--| The methods a route is listed under: its own, and `HEAD` for a `Get`
--| route where no route of `routes` takes `HEAD` at its address.
def Http.OpenApi.methods (routes: List (Http.Route e)) (route: Http.Route e): List Http.Method :=
  let address := Http.OpenApi.address route
  let headed := routes.any (other => other.method.name == "HEAD" ∧ Http.OpenApi.address other == address)
  if route.method.name == "GET" ∧ ¬headed then [route.method, Head] else [route.method]

--| An OpenAPI 3.1 document for `routes`, as JSON: `.toText` writes it.
--| `title` and `version` are the service's own, which the document must
--| have. Routes at one address are one entry of `paths`, in the order the
--| addresses first appear; where two routes take one method at one
--| address (holes of different kinds), the first is listed. The file doc
--| says what is in it and what isn't.
def Http.OpenApi.document (title version: Text) (routes: Http.Routes e): Json :=
  let addresses := routes.foldLeft [] (seen route =>
    let address := Http.OpenApi.address route
    if address ∈ seen then seen else seen ++ [address])
  let paths := addresses.map (address =>
    (
      address,
      JObject
        (Http.OpenApi.firstOfEach
          [ for route in routes,
                method in Http.OpenApi.methods routes route,
                if Http.OpenApi.address route == address =>
            (method.name.toAsciiLower, Http.OpenApi.operation method route) ])
    ))
  let bodies := routes.flatMap (route => (route.body.map Http.OpenApi.schemas).getOrElse [])
  JObject [
    ("openapi", JText "3.1.0"),
    ("info", JObject [("title", JText title), ("version", JText version)]),
    ("paths", JObject paths),
    (
      "components",
      JObject [("schemas", JObject (Http.OpenApi.firstOfEach ([("ApiError", Http.OpenApi.apiError)] ++ bodies)))]
    )
  ]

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
  { name = "prices", shape = SMap (SInt Quoted) },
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
    == "{\"Order\":{\"type\":\"object\",\"properties\":{\"note\":{\"anyOf\":[{\"type\":\"string\"},{\"type\":\"null\"}]},\"gift\":{\"anyOf\":[{\"type\":\"array\",\"items\":{\"anyOf\":[{\"type\":\"boolean\"},{\"type\":\"null\"}]},\"minItems\":1,\"maxItems\":1},{\"type\":\"null\"}]},\"extra\":{\"anyOf\":[{},{\"type\":\"null\"}]},\"count\":{\"type\":\"integer\",\"minimum\":0},\"prices\":{\"type\":\"object\",\"additionalProperties\":{\"type\":\"string\",\"pattern\":\"^(0|-?[1-9][0-9]*)$\"}},\"tree\":{\"$ref\":\"#/components/schemas/Tree\"},\"balance\":{\"type\":\"integer\",\"minimum\":-9007199254740991,\"maximum\":9007199254740991}},\"required\":[\"prices\",\"tree\",\"balance\"]},\"Tree\":{\"oneOf\":[{\"type\":\"object\",\"properties\":{\"kind\":{\"const\":\"Leaf\"}},\"required\":[\"kind\"]},{\"type\":\"object\",\"properties\":{\"kind\":{\"const\":\"Node\"},\"label\":{\"type\":\"string\"},\"children\":{\"type\":\"array\",\"items\":{\"$ref\":\"#/components/schemas/Tree\"}}},\"required\":[\"kind\",\"label\",\"children\"]}]}}"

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
