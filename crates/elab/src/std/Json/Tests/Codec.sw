import Described.Data (DList, DCase)
import Described.Shape (SList, SOption, SRecord, SUnion, SRef)
import Json.Tests.Figure (Dot, Circle, Polygon)
import Json.Tests.Tree (Leaf, Node)

-- Tests of `Json.Codec`: the library's instances, and instances for a
-- record, a record with a proof, a union and a type that holds itself, each
-- written by hand as a mark on the type is to generate them.

--| A weight a courier takes. The number is written with all its digits
--| (`Json.digits`), and reading checks the proof again.
type Json.Tests.Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

instance Json.Tests.Weight.json: Json.Codec Json.Tests.Weight := {
  described = {
    shape = SRecord "Weight" [{ name = "grams", shape = Json.digits.described.shape }],
    toData = weight => DCase 0 [Json.digits.described.toData weight.grams],
    fromData = match
      | DCase 0 [grams] => (Json.digits.described.fromData grams).flatMap (grams =>
        if h: 0 < grams ∧ grams ≤ 30000 then Ok { grams, ok = h }
        else Described.refuse "a Weight needs 0 < grams ∧ grams ≤ 30000")
      | _ => Described.notA "Weight"
  }
}

--| A record with an optional field and a field with a default.
type Json.Tests.Parcel = {
  weight: SafeNat,
  note: Option Text,
  fragile: Bool := False
}

instance Json.Tests.Parcel.json: Json.Codec Json.Tests.Parcel := {
  described = {
    shape = SRecord "Parcel" [
      { name = "weight", shape = Json.shapeOf SafeNat },
      { name = "note", shape = Json.shapeOf (Option Text) },
      { name = "fragile", shape = Json.shapeOf Bool, default = Some (Json.dataOf False) }
    ],
    toData = parcel => DCase 0 [Json.dataOf parcel.weight, Json.dataOf parcel.note, Json.dataOf parcel.fragile],
    fromData = match
      | DCase 0 [weight, note, fragile] => (Json.valueOf weight).flatMap (weight =>
        (Json.valueOf note).flatMap (note => (Json.valueOf fragile).map (fragile => { weight, note, fragile })))
      | _ => Described.notA "Parcel"
  }
}

--| A record that holds records and lists of them.
type Json.Tests.Order = {
  parcel: Json.Tests.Parcel,
  others: List Json.Tests.Parcel,
  limit: Json.Tests.Weight
}

instance Json.Tests.Order.json: Json.Codec Json.Tests.Order := {
  described = {
    shape = SRecord "Order" [
      { name = "parcel", shape = Json.shapeOf Json.Tests.Parcel },
      { name = "others", shape = Json.shapeOf (List Json.Tests.Parcel) },
      { name = "limit", shape = Json.shapeOf Json.Tests.Weight }
    ],
    toData = order => DCase 0 [Json.dataOf order.parcel, Json.dataOf order.others, Json.dataOf order.limit],
    fromData = match
      | DCase 0 [parcel, others, limit] => (Json.valueOf parcel).flatMap (parcel =>
        (Json.valueOf others).flatMap (others => (Json.valueOf limit).map (limit => { parcel, others, limit })))
      | _ => Described.notA "Order"
  }
}

--| A union: a constructor with no fields, with one and with two.
type Json.Tests.Figure =
  | Dot
  | Circle (radius: SafeNat)
  | Polygon (points: List SafeInt) (closed: Bool)

instance Json.Tests.Figure.json: Json.Codec Json.Tests.Figure := {
  described = {
    shape = SUnion "Figure" "tag" [
      { tag = "Dot", fields = [] },
      { tag = "Circle", fields = [{ name = "radius", shape = Json.shapeOf SafeNat }] },
      {
        tag = "Polygon",
        fields = [
          { name = "points", shape = Json.shapeOf (List SafeInt) },
          { name = "closed", shape = Json.shapeOf Bool }
        ]
      }
    ],
    toData = match
      | Dot => DCase 0 []
      | Circle radius => DCase 1 [Json.dataOf radius]
      | Polygon points closed => DCase 2 [Json.dataOf points, Json.dataOf closed],
    fromData = match
      | DCase 0 [] => Ok Dot
      | DCase 1 [radius] => (Json.valueOf radius).map Circle
      | DCase 2 [points, closed] =>
        (Json.valueOf points).flatMap (points => (Json.valueOf closed).map (closed => Polygon points closed))
      | _ => Described.notA "Figure"
  }
}

--| A type that holds itself, in a list: the list's conversions are helper
--| functions, so that each is a recursion the checker can follow.
type Json.Tests.Tree =
  | Leaf (weight: SafeNat)
  | Node (label: Text) (children: List Json.Tests.Tree)

def Json.Tests.Tree.toData: (tree: Json.Tests.Tree) → Described.Data
  | Leaf weight => DCase 0 [Json.dataOf weight]
  | Node label children => DCase 1 [Json.dataOf label, DList (Json.Tests.Tree.allToData children)]

def Json.Tests.Tree.allToData: (trees: List Json.Tests.Tree) → List Described.Data
  | [] => []
  | [tree, ..rest] => [tree.toData, ..Json.Tests.Tree.allToData rest]

def Json.Tests.Tree.fromData: (data: Described.Data) → Result Json.Tests.Tree Described.Refusal
  | DCase 0 [weight] => (Json.valueOf weight).map Leaf
  | DCase 1 [label, DList children] =>
    (Json.valueOf label).flatMap (label => (Json.Tests.Tree.allFromData children).map (children => Node label children))
  | _ => Described.notA "Tree"

def Json.Tests.Tree.allFromData: (items: List Described.Data) → Result (List Json.Tests.Tree) Described.Refusal
  | [] => Ok []
  | [item, ..rest] =>
    match Json.Tests.Tree.fromData item, Json.Tests.Tree.allFromData rest with
      | Ok tree, Ok trees => Ok [tree, ..trees]
      | Err why, _ => Err why
      | _, Err why => Err why

instance Json.Tests.Tree.json: Json.Codec Json.Tests.Tree := {
  described = {
    shape = SUnion "Tree" "tag" [
      { tag = "Leaf", fields = [{ name = "weight", shape = Json.shapeOf SafeNat }] },
      {
        tag = "Node",
        fields = [{ name = "label", shape = Json.shapeOf Text }, { name = "children", shape = SList (SRef "Tree") }]
      }
    ],
    toData = Json.Tests.Tree.toData,
    fromData = Json.Tests.Tree.fromData
  }
}

--| A record that holds itself in an option, in a list of options, and an
--| option of an option: every place where `null` has to be told from a value.
type Json.Tests.Chain = {
  value: SafeNat,
  next: Option Json.Tests.Chain,
  gaps: List (Option Json.Tests.Chain),
  maybe: Option (Option Text)
}

def Json.Tests.Chain.toData: (chain: Json.Tests.Chain) → Described.Data
  | { value, next, gaps, maybe } => DCase 0 [
    Json.dataOf value,
    Json.Tests.Chain.optionToData next,
    DList (Json.Tests.Chain.gapsToData gaps),
    Json.dataOf maybe
  ]

def Json.Tests.Chain.optionToData: (option: Option Json.Tests.Chain) → Described.Data
  | None => DCase 0 []
  | Some chain => DCase 1 [chain.toData]

def Json.Tests.Chain.gapsToData: (gaps: List (Option Json.Tests.Chain)) → List Described.Data
  | [] => []
  | [gap, ..rest] => [Json.Tests.Chain.optionToData gap, ..Json.Tests.Chain.gapsToData rest]

def Json.Tests.Chain.fromData: (data: Described.Data) → Result Json.Tests.Chain Described.Refusal
  | DCase 0 [valueData, nextData, DList gapsData, maybeData] =>
    let value: Result SafeNat Described.Refusal := Json.valueOf valueData
    let maybe: Result (Option (Option Text)) Described.Refusal := Json.valueOf maybeData
    match value, Json.Tests.Chain.optionFromData nextData, Json.Tests.Chain.gapsFromData gapsData, maybe with
      | Ok value, Ok next, Ok gaps, Ok maybe => Ok { value, next, gaps, maybe }
      | Err why, _, _, _ => Err why
      | _, Err why, _, _ => Err why
      | _, _, Err why, _ => Err why
      | _, _, _, Err why => Err why
  | _ => Described.notA "Chain"

def Json.Tests.Chain.optionFromData: (data: Described.Data) → Result (Option Json.Tests.Chain) Described.Refusal
  | DCase 0 [] => Ok None
  | DCase 1 [chainData] => (Json.Tests.Chain.fromData chainData).map Some
  | _ => Described.notA "Option"

def Json.Tests.Chain.gapsFromData: (items: List Described.Data)
      → Result (List (Option Json.Tests.Chain)) Described.Refusal
  | [] => Ok []
  | [item, ..rest] =>
    match Json.Tests.Chain.optionFromData item, Json.Tests.Chain.gapsFromData rest with
      | Ok gap, Ok gaps => Ok [gap, ..gaps]
      | Err why, _ => Err why
      | _, Err why => Err why

instance Json.Tests.Chain.json: Json.Codec Json.Tests.Chain := {
  described = {
    shape = SRecord "Chain" [
      { name = "value", shape = Json.shapeOf SafeNat },
      { name = "next", shape = SOption (SRef "Chain") },
      { name = "gaps", shape = SList (SOption (SRef "Chain")) },
      { name = "maybe", shape = Json.shapeOf (Option (Option Text)) }
    ],
    toData = Json.Tests.Chain.toData,
    fromData = Json.Tests.Chain.fromData
  }
}

def Json.Tests.link (value: SafeNat): Json.Tests.Chain := { value, next = None, gaps = [], maybe = None }

--| The text of a value's JSON read back as the same type: `Ok` of the
--| value when the round trip holds.
def Json.Tests.back [auto codec: Json.Codec a] (value: a): Result a Json.Error :=
  Json.decodeText (Json.encodeText value)

--| What decoding this text as an `a` says is wrong; "" if nothing.
def Json.Tests.problem (a: Type) [auto codec: Json.Codec a] (text: Text): Text :=
  match (Json.decodeText text: Result a Json.Error) with
    | Ok _ => ""
    | Err error => error.message

def Json.Tests.parcel: Json.Tests.Parcel := { weight = 1200, note = Some "leave with a neighbour", fragile = True }

def Json.Tests.oak: Json.Tests.Tree := Node "oak" [Leaf 3, Node "bough" [Leaf 1, Leaf 2], Node "twig" []]

test "Json.Codec: text, booleans and bounded numbers" :=
  [Json.encodeText "IV27 4AA", Json.encodeText True, Json.encodeText (1200: SafeNat), Json.encodeText (-5: SafeInt)]
    == ["\"IV27 4AA\"", "true", "1200", "-5"]
    ∧ Json.Tests.back "IV27 4AA" == Ok "IV27 4AA"
    ∧ Json.Tests.back False == Ok False
    ∧ Json.Tests.back (9007199254740991: SafeNat) == Ok 9007199254740991
    ∧ Json.Tests.back (-9007199254740991: SafeInt) == Ok (-9007199254740991)

test "Json.Codec: a SafeNat reads any whole number in its bounds, and nothing else" :=
  ["1200", "1200.0", "1.2e3", "-0", "9007199254740991"].map (text => (Json.decodeText text: Result SafeNat Json.Error))
    == [Ok 1200, Ok 1200, Ok 1200, Ok 0, Ok 9007199254740991]
    ∧ ["\"1200\"", "1200.5", "9007199254740993", "1e1000000000", "-1", "null"].map (Json.Tests.problem SafeNat)
      == ["expected a whole number, found \"1200\"", "expected a whole number, found 1200.5",
        "expected a whole number from 0 to 9007199254740991, found 9007199254740993",
        "expected a whole number from 0 to 9007199254740991, found 1e1000000000",
        "expected a whole number from 0 to 9007199254740991, found -1", "expected a whole number, found null"]
    ∧ ["-9007199254740992", "0.5"].map (Json.Tests.problem SafeInt)
      == ["expected a whole number from -9007199254740991 to 9007199254740991, found -9007199254740992",
        "expected a whole number, found 0.5"]

test "Json.digits: a Nat of any size as a number, read only from digits" :=
  Json.encodeText (1180591620717411303424: Nat) [codec := Json.digits] == "1180591620717411303424"
    ∧ Json.decodeText "1180591620717411303424" [codec := Json.digits] == Ok 1180591620717411303424
    ∧ Json.decodeText "-0" [codec := Json.digits] == Ok 0
    ∧ ["1200.0", "1.2e3", "\"1200\"", "-3"].map (Json.Tests.problem Nat [codec := Json.digits])
      == ["expected a whole number written out in full, found 1200.0",
        "expected a whole number written out in full, found 1200", "expected a whole number, found \"1200\"",
        "expected a whole number of 0 or more, found -3"]
    ∧ Json.decodeText "-1180591620717411303424" [codec := Json.intDigits] == Ok (-1180591620717411303424)

test "Json.text: a Nat of any size in quotes, read only as we write it" :=
  Json.encodeText (9007199254740993: Nat) [codec := Json.text] == "\"9007199254740993\""
    ∧ Json.decodeText "\"9007199254740993\"" [codec := Json.text] == Ok 9007199254740993
    ∧ ["1200", "\"01\"", "\"+1\"", "\" 1\"", "\"ten\"", "\"-0\""].map (Json.Tests.problem Nat [codec := Json.text])
      == ["expected a whole number in quotes, found 1200", "expected a whole number in quotes, found \"01\"",
        "expected a whole number in quotes, found \"+1\"", "expected a whole number in quotes, found \" 1\"",
        "expected a whole number in quotes, found \"ten\"", "expected a whole number in quotes, found \"-0\""]
    ∧ Json.encodeText (-12: Int) [codec := Json.intText] == "\"-12\""
    ∧ Json.decodeText "\"-12\"" [codec := Json.intText] == Ok (-12)
    ∧ Json.Tests.problem Int [codec := Json.intText] "\"-0\"" == "expected a whole number in quotes, found \"-0\""

test "Json.Codec: lists, and where an item is wrong" :=
  Json.encodeText ["a", "b"] == "[\"a\",\"b\"]"
    ∧ Json.Tests.back ([[1, 2], [], [3]]: List (List SafeNat)) == Ok [[1, 2], [], [3]]
    ∧ Json.Tests.problem (List (List SafeNat)) "[[1],[2,\"x\"]]" == "[1][1]: expected a whole number, found \"x\""
    ∧ Json.Tests.problem (List Text) "{}" == "expected a list, found {}"

test "Json.Codec: an option is null or the value; an option of an option wraps the value in a list" :=
  [Json.encodeText (Some "x"), Json.encodeText (None: Option Text)] == ["\"x\"", "null"]
    ∧ [
      Json.encodeText (Some (Some "x")),
      Json.encodeText (Some (None: Option Text)),
      Json.encodeText (None: Option (Option Text))
    ]
      == ["[\"x\"]", "[null]", "null"]
    ∧ Json.Tests.back (Some (None: Option Text)) == Ok (Some None)
    ∧ Json.Tests.back (None: Option (Option Text)) == Ok None
    ∧ Json.Tests.back
      ([Some (Some (Some 1)), Some (Some None), Some None, None]: List (Option (Option (Option SafeNat))))
      == Ok [Some (Some (Some 1)), Some (Some None), Some None, None]
    ∧ Json.Tests.back (Some JNull) == Ok (Some JNull)
    ∧ Json.Tests.back (Some Dot) == Ok (Some Dot)
    ∧ Json.Tests.problem (Option (Option Text)) "\"x\"" == "expected null or a list of one item, found \"x\""

test "Json.Codec: a map with text keys is an object" :=
  let stock: Map Text SafeNat := [("pears", 3), ("apples", 12)].toMap
  Json.encodeText stock == "{\"apples\":12,\"pears\":3}"
    ∧ Json.Tests.back stock == Ok stock
    ∧ Json.Tests.problem (Map Text SafeNat) "{\"apples\":12,\"pears\":\"three\"}"
      == "pears: expected a whole number, found \"three\""

test "Json.Codec: free-form JSON is itself" :=
  let json := JObject [("a", JList [JNull, JBool True, JNumber { digits = 125, exponent = -1 }]), ("b", JText "x")]
  Json.encode json == json ∧ Json.decode json == Ok json

test "Json.Codec: a record, out and back" :=
  Json.encodeText Json.Tests.parcel == "{\"weight\":1200,\"note\":\"leave with a neighbour\",\"fragile\":true}"
    ∧ Json.Tests.back Json.Tests.parcel == Ok Json.Tests.parcel

test "Json.Codec: an optional field that is None is left out, and read back from a missing key or null" :=
  let plain: Json.Tests.Parcel := { weight = 5, note = None }
  Json.encodeText plain == "{\"weight\":5,\"fragile\":false}"
    ∧ Json.decodeText "{\"weight\":5,\"fragile\":false}" == Ok plain
    ∧ Json.decodeText "{\"weight\":5,\"note\":null,\"fragile\":false}" == Ok plain

test "Json.Codec: a missing field takes its default, or is refused" :=
  Json.decodeText "{\"weight\":5}" == Ok ({ weight = 5, note = None, fragile = False }: Json.Tests.Parcel)
    ∧ Json.Tests.problem Json.Tests.Parcel "{\"note\":\"x\"}" == "missing field \"weight\""
    ∧ Json.Tests.problem Json.Tests.Order "{\"parcel\":{},\"others\":[],\"limit\":{\"grams\":1}}"
      == "parcel: missing field \"weight\""

test "Json.Codec: keys a record doesn't have are skipped, in any order" :=
  Json.decodeText "{\"colour\":\"red\",\"fragile\":true,\"weight\":5,\"extra\":{\"weight\":\"x\"}}"
    == Ok ({ weight = 5, note = None, fragile = True }: Json.Tests.Parcel)

test "Json.Codec: an error names the path to the wrong field" :=
  ["{\"parcel\":{\"weight\":\"ten\"},\"others\":[],\"limit\":{\"grams\":1}}",
    "{\"parcel\":{\"weight\":1},\"others\":[{\"weight\":1},{\"weight\":2,\"note\":7}],\"limit\":{\"grams\":1}}",
    "{\"parcel\":{\"weight\":1},\"others\":{},\"limit\":{\"grams\":1}}",
    "{\"parcel\":[],\"others\":[],\"limit\":{\"grams\":1}}", "[]"].map
    (Json.Tests.problem Json.Tests.Order)
    == ["parcel.weight: expected a whole number, found \"ten\"", "others[1].note: expected text, found 7",
      "others: expected a list, found {}", "parcel: expected an object, found []", "expected an object, found []"]

test "Json.Codec: a proof field is checked again when a value is read" :=
  let order: Json.Tests.Order := { parcel = Json.Tests.parcel, others = [], limit = { grams = 30000, ok = byDecision } }
  (Json.Tests.back order).map (order => (order.parcel, order.limit.grams)) == Ok (Json.Tests.parcel, 30000)
    ∧ Json.Tests.problem Json.Tests.Weight "{\"grams\":5000000}" == "a Weight needs 0 < grams ∧ grams ≤ 30000"
    ∧ Json.Tests.problem Json.Tests.Weight "{\"grams\":0}" == "a Weight needs 0 < grams ∧ grams ≤ 30000"

test "Json.Codec: a union is an object with its constructor's tag" :=
  [Dot, Circle 3, Polygon [0, -2, 5] True].map Json.encodeText
    == ["{\"tag\":\"Dot\"}", "{\"tag\":\"Circle\",\"radius\":3}",
      "{\"tag\":\"Polygon\",\"points\":[0,-2,5],\"closed\":true}"]
    ∧ [Dot, Circle 3, Polygon [0, -2, 5] True].map Json.Tests.back
      == [Ok Dot, Ok (Circle 3), Ok (Polygon [0, -2, 5] True)]
    ∧ Json.decodeText "{\"radius\":3,\"tag\":\"Circle\"}" == Ok (Circle 3)

test "Json.Codec: a union's tag missing, unknown or not text, and a wrong field of its constructor" :=
  ["{\"radius\":3}", "{\"tag\":\"Square\"}", "{\"tag\":3}", "{\"tag\":\"Circle\"}",
    "{\"tag\":\"Polygon\",\"points\":[1,\"x\"],\"closed\":true}", "\"Dot\""].map
    (Json.Tests.problem Json.Tests.Figure)
    == ["missing field \"tag\"", "tag: no case \"Square\": expected \"Dot\" or \"Circle\" or \"Polygon\"",
      "tag: expected text, found 3", "missing field \"radius\"", "points[1]: expected a whole number, found \"x\"",
      "expected an object, found \"Dot\""]

test "Json.Codec: a type that holds itself" :=
  Json.encodeText (Node "oak" [Leaf 3, Node "twig" []])
    == "{\"tag\":\"Node\",\"label\":\"oak\",\"children\":[{\"tag\":\"Leaf\",\"weight\":3},{\"tag\":\"Node\",\"label\":\"twig\",\"children\":[]}]}"
    ∧ Json.Tests.back Json.Tests.oak == Ok Json.Tests.oak
    ∧ Json.Tests.problem Json.Tests.Tree
        "{\"tag\":\"Node\",\"label\":\"oak\",\"children\":[{\"tag\":\"Node\",\"label\":\"bough\",\"children\":[{\"tag\":\"Leaf\",\"weight\":\"heavy\"}]}]}"
      == "children[0].children[0].weight: expected a whole number, found \"heavy\""

test "Json.Codec: a record that holds itself in options, and an optional field that may hold null" :=
  let chain: Json.Tests.Chain := {
    value = 1,
    next = Some { Json.Tests.link 2 | maybe = Some None },
    gaps = [None, Some (Json.Tests.link 3), None],
    maybe = Some (Some "x")
  }
  Json.encodeText chain
    == "{\"value\":1,\"next\":{\"value\":2,\"gaps\":[],\"maybe\":null},\"gaps\":[null,{\"value\":3,\"gaps\":[]},null],\"maybe\":\"x\"}"
    ∧ Json.Tests.back chain == Ok chain
    ∧ Json.Tests.problem Json.Tests.Chain "{\"value\":1,\"gaps\":[null,7]}"
      == "gaps[1]: expected an object or null, found 7"
    ∧ Json.Tests.problem Json.Tests.Chain "{\"value\":1,\"gaps\":[],\"next\":{\"value\":2,\"gaps\":[{}]}}"
      == "next.gaps[0]: missing field \"value\""

test "Described.Refusal: a value's own check says where the value is" :=
  Json.Tests.problem (List Json.Tests.Weight) "[{\"grams\":5},{\"grams\":0}]"
    == "[1]: a Weight needs 0 < grams ∧ grams ≤ 30000"

test "Json.Codec.via: a type written as another's JSON" :=
  let codec: Json.Codec Json.Tests.Weight := Json.Codec.via [inner := Json.text] (.grams) (grams =>
    if h: 0 < grams ∧ grams ≤ 30000 then Ok { grams, ok = h } else Err "too heavy")
  Json.encodeText ({ grams = 1200, ok = byDecision }: Json.Tests.Weight) [codec := codec] == "\"1200\""
    ∧ (Json.decodeText "\"1200\"" [codec := codec]).map .grams == Ok 1200
    ∧ Json.Tests.problem Json.Tests.Weight [codec := codec] "\"50000\"" == "too heavy"

test "Json.outline: a type's JSON form on one line" :=
  [
    Json.outline Json.Tests.Parcel,
    Json.outline Json.Tests.Order,
    Json.outline Json.Tests.Figure,
    Json.outline Json.Tests.Tree,
    Json.outline (Map Text (List (Option Json))),
    Json.outline Nat [codec := Json.text]
  ]
    == ["{weight: SafeNat, note?: Text, fragile?: Bool}",
      "{parcel: {weight: SafeNat, note?: Text, fragile?: Bool}, others: [{weight: SafeNat, note?: Text, fragile?: Bool}], limit: {grams: Nat}}",
      "Dot | Circle {radius: SafeNat} | Polygon {points: [SafeInt], closed: Bool}",
      "Tree = Leaf {weight: SafeNat} | Node {label: Text, children: [Tree]}", "{Text: [[Json]?]}", "\"Nat\""]

--| A field that may be left out, `null` or a value, and the same with a
--| default.
@[json]
type Json.Tests.Gift = { gift: Option (Option Bool) }

@[json]
type Json.Tests.GiftDefault = { gift: Option (Option Bool) := None }

test "Json.Codec: an option of an option as a field, whose default takes the key left out from None" :=
  let gifts: List (Option (Option Bool)) := [None, Some None, Some (Some True)]
  gifts.map (gift => Json.encodeText ({ gift }: Json.Tests.Gift)) == ["{}", "{\"gift\":null}", "{\"gift\":true}"]
    ∧ gifts.map (gift => Json.encodeText ({ gift }: Json.Tests.GiftDefault))
      == ["{\"gift\":null}", "{\"gift\":[null]}", "{\"gift\":[true]}"]
    ∧ gifts.all (gift =>
      Json.decode (Json.encode ({ gift }: Json.Tests.Gift)) == Ok ({ gift }: Json.Tests.Gift)
        ∧ Json.decode (Json.encode ({ gift }: Json.Tests.GiftDefault)) == Ok ({ gift }: Json.Tests.GiftDefault))
    ∧ [Json.outline Json.Tests.Gift, Json.outline Json.Tests.GiftDefault] == ["{gift?: Bool?}", "{gift?: [Bool?]?}"]

test "Json.outline: a name for a type inside itself is written where that type begins, in the middle too" :=
  let step := SRecord "Step" [{ name = "then", shape = SList (SOption (SRef "Step")) }]
  let far := SRecord "Far" [{ name = "back", shape = SRef "Step" }, { name = "again", shape = SRef "Far" }]
  [
    Json.outlineOf (SList (SOption step)),
    Json.outlineOf (SRecord "Plan" [{ name = "first", shape = step }, { name = "rest", shape = SList step }]),
    Json.outlineOf (SRecord "Step" [{ name = "far", shape = SOption far }, { name = "inner", shape = step }])
  ]
    == ["[(Step = {then: [Step?]})?]", "{first: (Step = {then: [Step?]}), rest: [Step = {then: [Step?]}]}",
      "Step = {far?: (Far = {back: Step, again: Far}), inner: (Step = {then: [Step?]})}"]

test "Json: a number in quotes is read whatever its length" :=
  let long := "9".repeat 1001
  Json.toNat Described.Written.Quoted (JText long) == Ok (Described.Data.DNat (Nat.pow 10 1001 - 1))
    ∧ Json.toInt Described.Written.Quoted (JText ("-" ++ long))
      == Ok (Described.Data.DInt (Nat.pow 10 1001 - 1).toInt.neg)

test "Json.Error.message: a direction mark in the text that was read is written out" :=
  [(Json.parse "{\"a\u{202e}b\":1,\"a\u{202e}b\":2}").mapError (.message), (Json.parse "\u{202e}").mapError (.message)]
    == [
      Err "line 1, column 10: the key \"a\\u{202e}b\" a second time",
      Err "line 1, column 1: expected a value, found '\\u{202e}'"
    ]
    ∧ (Json.toNat Described.Written.Bounded (JText "x\u{2066}y")).mapError (.message)
      == Err "expected a whole number, found \"x\\u{2066}y\""
    ∧ Json.parse "\"x\u{202e}y\"" == Ok (JText "x\u{202e}y")

test "Json: a moment and a day are their standard texts, both ways" :=
  let moment := Instant.at (Date.of 2026 12 24) 14 8 1 (microsecond := 500000)
  (Json.encodeText moment, Json.encodeText (Date.of 2026 12 24)) == ("\"2026-12-24T14:08:01.500Z\"", "\"2026-12-24\"")
    ∧ Json.decodeText "\"2026-12-24T15:08:01.5+01:00\"" == Ok moment
    ∧ Json.decodeText "\"2026-12-24\"" == Ok (Date.of 2026 12 24)
    ∧ Json.decodeText "[\"2026-12-24\",null]" == Ok [Some (Date.of 2026 12 24), None]

test "Json: what isn't a moment or a day is refused, saying what was expected" :=
  let moment := (text: Text) => (Json.decodeText text: Result Instant Json.Error).mapError (.message)
  let day := (text: Text) => (Json.decodeText text: Result Date Json.Error).mapError (.message)
  [
    moment "\"2026-12-24\"",
    moment "\"2026-12-24T14:08:01\"",
    moment "\"2026-12-24T14:08:01.123456789Z\"",
    moment "1798121281"
  ]
    == [
      Err "expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found \"2026-12-24\"",
      Err "expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found \"2026-12-24T14:08:01\"",
      Err
          "expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found \"2026-12-24T14:08:01.123456789Z\"",
      Err "expected a moment such as \"2026-12-24T14:08:01Z\" (six decimals at most), found 1798121281"
    ]
    ∧ day "\"24/12/2026\"" == Err "expected a day such as \"2026-12-24\", found \"24/12/2026\""

test "Json: a moment after the year 9999 is written, and refused when read" :=
  let late := Instant.at (Date.of 10000 1 1) 0 0 0
  (Json.encodeText late, (Json.decode (Json.encode late) == Ok late)) == ("\"10000-01-01T00:00:00Z\"", False)

test "Json: a moment in seconds or milliseconds, before 1970 too, loses what is smaller" :=
  let both := (codec: Json.Codec Instant) =>
    (instant: Instant) => (Json.encodeText instant, Json.decode (Json.encode instant) == Ok instant)
  [
    both Json.seconds (Instant.ofSeconds (-5)),
    both Json.seconds (Instant.ofMillis (-1)),
    both Json.millis (Instant.ofMillis (-1))
  ]
    == [("-5", True), ("-1", False), ("-1", True)]

test "Json: a whole number is read in quotes or not, and an exponent in neither" :=
  let read := (codec: Json.Codec Nat) => (text: Text) => (Json.decodeText text: Result Nat Json.Error).toOption
  let readInt := (codec: Json.Codec Int) => (text: Text) => (Json.decodeText text: Result Int Json.Error).toOption
  let texts := ["7", "\"7\"", "\"07\"", "7.5", "\"\"", "null", "-7", "\"-7\""]
  texts.map (read Json.eitherText) == [Some 7, Some 7, None, None, None, None, None, None]
    ∧ texts.map (read Json.eitherDigits) == [Some 7, Some 7, None, None, None, None, None, None]
    ∧ texts.map (readInt Json.eitherIntText) == [Some 7, Some 7, None, None, None, None, Some (-7), Some (-7)]
    ∧ texts.map (readInt Json.eitherIntDigits) == [Some 7, Some 7, None, None, None, None, Some (-7), Some (-7)]

test "Json.outline: a moment and a day say their form" :=
  Json.outline (List Instant) == "[Text(date-time)]" ∧ Json.outline Date == "Text(date)"

--| A colour as three numbers, `null` where it is see-through: a codec by
--| hand with a meaning for `null` of its own.
type Json.Tests.Paint = | Clear | Grey (level: SafeNat)

instance Json.Tests.Paint.json: Json.Codec Json.Tests.Paint :=
  Json.Codec.viaExplained
    (match
      | Json.Tests.Paint.Clear => JNull
      | Json.Tests.Paint.Grey level => JList [Json.encode level])
    (match
      | JNull => Ok Json.Tests.Paint.Clear
      | json => (Json.decode json: Result (List SafeNat) Json.Error).flatMap (match
        | [level] => Ok (Json.Tests.Paint.Grey level)
        | _ => Json.mismatch "a list of one level" json))

@[json]
type Json.Tests.Wall = {
  paint: Option Json.Tests.Paint,
  trim: Option Json.Tests.Paint := None,
  free: Option Json,
  doors: List (Option Json.Tests.Paint) := []
}

def Json.Tests.wall (text: Text): Result Json.Tests.Wall Text := (Json.decodeText text).mapError (.message)

test "Json: null in an Option is None whatever its codec, one by hand over Json too" :=
  let none: Json.Tests.Wall := { paint = None, free = None }
  let grey := Some (Json.Tests.Paint.Grey 5)
  ["{}", "{\"paint\":null}", "{\"trim\":null}", "{\"paint\":[5],\"trim\":[5],\"doors\":[null,[5]]}"].map Json.Tests.wall
    == [Ok none, Ok none, Ok none, Ok { none | paint = grey, trim = grey, doors = [None, grey] }]
    ∧ Json.Tests.wall "{\"free\":null}" == Ok { none | free = Some JNull }

test "Json: a value that its codec writes as null is in a list of one in an Option, and is read back" :=
  let clear := Some Json.Tests.Paint.Clear
  let wall: Json.Tests.Wall := { paint = clear, trim = clear, free = None, doors = [clear, None] }
  Json.encodeText wall == "{\"paint\":[null],\"trim\":[null],\"doors\":[[null],null]}"
    ∧ Json.decodeText (Json.encodeText wall) == Ok wall
    ∧ ([JNull, JList [JNull], JList [JList [JNull]], JList [], JList [JNull, JNull]]: List Json).map (json =>
      let codec: Json.Codec Json := Json.Codec.via id Ok
      (Json.decode
        [codec := Option.instJsonCodec [codec := codec]]
        (Json.encode [codec := Option.instJsonCodec [codec := codec]] (Some json))
        == Ok (Some json)))
      == [True, True, True, True, True]

--| Every paint is read back from its JSON, and so every option of one,
--| though a codec by hand writes one of them as `null`.
theorem Json.Tests.faithfulPaint: Json.Faithful Json.Tests.Paint Json.Tests.Paint.json :=
  Json.faithfulViaExplained _ _ Json.faithfulJson (match
    | Json.Tests.Paint.Clear => byComputing
    | Json.Tests.Paint.Grey level =>
      rewrite Json.Faithful.decodeEncode (Json.faithfulList Json.faithfulSafeNat) [level])

theorem Json.Tests.faithfulPaints: Json.Faithful (Option Json.Tests.Paint) Option.instJsonCodec :=
  Json.faithfulOption Json.Tests.faithfulPaint

@[json]
type Json.Tests.HasId = { id: Text }

type Json.Tests.Buyer = { id: Text }

instance Json.Tests.Buyer.json: Json.Codec Json.Tests.Buyer :=
  Json.Codec.viaExplained (buyer => JText buyer.id) (match
    | JText "" => Err (Json.Error.own "an id can't be empty")
    | JText id =>
      if id.startsWith "sk_" then Err (Json.Error.quoting id (read => "${read} is a key, not an id")) else Ok { id }
    | json => (Json.decode json: Result Json.Tests.HasId Json.Error).map (found => { id = found.id }))

@[json]
type Json.Tests.Sale = {
  buyer: Option Json.Tests.Buyer,
  weight: Option (List Json.Tests.Buyer)
}

test "Json.Codec.viaExplained: a refusal keeps its path, and a log shows what the author says it may" :=
  let refused := (text: Text) =>
    match (Json.decodeText text: Result Json.Tests.Sale Json.Error) with
      | Err error => (error.message, error.shown)
      | Ok _ => ("", "")
  ["{\"buyer\":{\"id\":7}}", "{\"buyer\":{\"name\":\"Bea\"}}", "{\"weight\":[\"a\",7]}", "{\"buyer\":\"\"}",
        "{\"buyer\":\"sk_1\"}"].map refused
    == [
      ("buyer.id: expected text, found 7", "buyer.id: expected text, found ***"),
      ("buyer: missing field \"id\"", "buyer: missing field \"id\""),
      ("weight[1]: expected an object, found 7", "weight[1]: expected an object, found ***"),
      ("buyer: an id can't be empty", "buyer: an id can't be empty"),
      ("buyer: sk_1 is a key, not an id", "buyer: *** is a key, not an id")
    ]

test "Json.Codec.viaExplained: JSON in a text that isn't JSON says where, and Json.Error.hidden says nothing to a log" :=
  let codec: Json.Codec Json.Tests.HasId := Json.Codec.viaExplained Json.encodeText (match
    | "none" => Err (Json.Error.hidden "none was given")
    | text => Json.decodeText text)
  let refused := (text: Text) =>
    match Json.decode [codec := codec] (JText text) with
      | Err error => (error.message, error.shown)
      | Ok _ => ("", "")
  [refused "{\"id\":7}", refused "{\"id\" 7}", refused "none"]
    == [
      ("id: expected text, found 7", "id: expected text, found ***"),
      ("line 1, column 7: expected ':', found '7'", "line 1, column 7: expected ':', found ***"),
      ("none was given", "refused by the type's own check")
    ]
