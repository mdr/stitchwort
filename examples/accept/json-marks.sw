-- `@[json]` on a type gives it its `Json.Codec`, written from the declaration
-- (docs/syntax.md, "Marks"), and four attributes say how parts of it are
-- written: `json.name`, `json.tag`, `json.text` and `json.digits`.

import Std (Bool, DecEq, Decidable, Eq, Int, Json, List, Nat, Option, Result, SafeNat, Text, byDecision)
import Std.Json.Error (Mismatch)
import Std.Json.Step (AtIndex, AtKey)

-- A proof field isn't written. Reading checks it again.
@[json]
type Weight = { grams: SafeNat, ok: 0 < grams.value ∧ grams.value ≤ 30000 }

-- A field's own key, a default for a missing field, and an optional field.
@[json]
type Parcel = {
  @[json.name "post_code"] postcode: Text,
  weight: Weight,
  fragile: Bool := False,
  note: Option Text
}

def Parcel.small: Parcel := { postcode = "IV27 4AA", weight = { grams = 250, ok = byDecision }, note = None }

test "a record, out" :=
  Json.encodeText Parcel.small == "{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250},\"fragile\":false}"

test "a record, back: the proof is found again" :=
  (Json.decodeText "{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250}}": Result Parcel Json.Error).map (parcel =>
    (parcel.weight.grams, parcel.fragile, parcel.note))
    == Ok (250, False, None)

test "a value that fails a proof field's fact is refused, with the fact" :=
  let read: Result Parcel Json.Error := Json.decodeText "{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":0}}"
  (read.map Json.encodeText).mapError .message == Err "weight: `Weight` needs 0 < grams.value ∧ grams.value ≤ 30000"

@[json]
type Batch = { parcels: List Parcel }

test "the refusal says where: the path to the record whose fact fails" :=
  let read: Result Batch Json.Error :=
    Json.decodeText
        "{\"parcels\":[{\"post_code\":\"IV27 4AA\",\"weight\":{\"grams\":250}},{\"post_code\":\"EH1 1AA\",\"weight\":{\"grams\":0}}]}"
  (read.map Json.encodeText).mapError .message
    == Err "parcels[1].weight: `Weight` needs 0 < grams.value ∧ grams.value ≤ 30000"

test "the outline" := Json.outline Parcel == "{post_code: Text, weight: {grams: SafeNat}, fragile?: Bool, note?: Text}"

-- A union: the key that says which constructor, and a constructor's own tag.
@[json, json.tag "kind"]
type Event =
  | @[json.name "booked"] Booked (parcel: Parcel)
  | @[json.name "collected"] Collected (@[json.name "at"] depot: Text)
  | Lost

test "a union, out and back" :=
  Json.encodeText (Collected "Lairg") == "{\"kind\":\"collected\",\"at\":\"Lairg\"}"
    ∧ Json.encodeText Lost == "{\"kind\":\"Lost\"}"
    ∧ (Json.decodeText "{\"at\":\"Lairg\",\"kind\":\"collected\"}": Result Event Json.Error).map Json.encodeText
      == Ok "{\"kind\":\"collected\",\"at\":\"Lairg\"}"

-- A plain `Nat` or `Int` can be any size, so its field says how it is written.
@[json]
type Ledger = {
  @[json.text] total: Nat,
  @[json.digits] entries: Nat,
  @[json.text] balance: Int
}

test "numbers of any size" :=
  Json.encodeText ({ total = 1180591620717411303424, entries = 1180591620717411303424, balance = -5 }: Ledger)
    == "{\"total\":\"1180591620717411303424\",\"entries\":1180591620717411303424,\"balance\":\"-5\"}"
    ∧ (Json.decodeText "{\"total\":\"7\",\"entries\":8,\"balance\":\"-9\"}": Result Ledger Json.Error).map (ledger =>
      (ledger.total, ledger.entries, ledger.balance))
      == Ok (7, 8, -9)

-- A new type is written as its contents.
@[json]
type ParcelId = new SafeNat

-- A type with a parameter converts when the parameter's type does.
@[json]
type Page (a: Type) = { items: List a, next: Option ParcelId }

test "a page of ids" :=
  Json.encodeText ({ items = [ParcelId 1, ParcelId 2], next = Some (ParcelId 3) }: Page ParcelId)
    == "{\"items\":[1,2],\"next\":3}"
    ∧ Json.outline (Page Text) == "{items: [Text], next?: SafeNat}"

-- A marked type may be declared below the types that hold it.
@[json]
type Basket = { lines: List Line }

@[json]
type Line = { item: Text, count: SafeNat }

test "a type declared below its use" :=
  Json.encodeText ({ lines = [{ item = "tea", count = 2 }] }: Basket) == "{\"lines\":[{\"item\":\"tea\",\"count\":2}]}"

-- A type that holds itself, directly and in lists and options.
@[json]
type Tree =
  | Leaf (value: SafeNat)
  | Node (label: Text) (children: List Tree) (spare: Option Tree)

def Tree.sample: Tree := Node "root" [Leaf 1, Node "inner" [Leaf 2] None] (Some (Leaf 3))

test "a tree, out and back" :=
  Json.encodeText Tree.sample
    == "{\"tag\":\"Node\",\"label\":\"root\",\"children\":[{\"tag\":\"Leaf\",\"value\":1},{\"tag\":\"Node\",\"label\":\"inner\",\"children\":[{\"tag\":\"Leaf\",\"value\":2}]}],\"spare\":{\"tag\":\"Leaf\",\"value\":3}}"
    ∧ (Json.decodeText (Json.encodeText Tree.sample): Result Tree Json.Error).map Json.encodeText
      == Ok (Json.encodeText Tree.sample)

-- A record that holds itself.
@[json]
type Folder = { name: Text, inside: List Folder }

test "a folder" :=
  Json.encodeText ({ name = "a", inside = [{ name = "b", inside = [] }] }: Folder)
    == "{\"name\":\"a\",\"inside\":[{\"name\":\"b\",\"inside\":[]}]}"

test "the path to what is wrong, through the marks" :=
  (Json.decodeText "{\"tag\":\"Node\",\"label\":\"root\",\"children\":[{\"tag\":\"Leaf\",\"value\":\"one\"}]}": Result
      Tree Json.Error)
    == Err (Mismatch [AtKey "children", AtIndex 0, AtKey "value"] "expected a whole number, found \"one\"")

-- A field with a default: a missing key means the default, so `None` is
-- written `null`. Where the value could itself be `null`, the field is
-- written as an option outside a record, `null` or `[x]`.
@[json]
type Defaults = {
  note: Option Text := Some "none given",
  nested: Option (Option Text) := Some None,
  free: Option Json := Some Json.JNull,
  plain: Option Text
}

def Defaults.parts (defaults: Defaults): (Option Text, Option (Option Text), Option Json, Option Text) :=
  (defaults.note, defaults.nested, defaults.free, defaults.plain)

def Defaults.comesBack (defaults: Defaults): Bool :=
  (Json.decodeText (Json.encodeText defaults): Result Defaults Json.Error).map .parts == Ok defaults.parts

test "a None beside a default is written, as null" :=
  Json.encodeText ({ note = None, nested = None, free = None, plain = None }: Defaults)
    == "{\"note\":null,\"nested\":null,\"free\":null}"
    ∧ Json.encodeText ({ plain = None }: Defaults) == "{\"note\":\"none given\",\"nested\":[null],\"free\":[null]}"
    ∧ Json.encodeText
      ({ note = Some "x", nested = Some (Some "y"), free = Some (Json.JBool True), plain = Some "z" }: Defaults)
      == "{\"note\":\"x\",\"nested\":[\"y\"],\"free\":[true],\"plain\":\"z\"}"

test "fields with defaults come back as they were" :=
  Defaults.comesBack { note = None, nested = None, free = None, plain = None }
    ∧ Defaults.comesBack { plain = None }
    ∧ Defaults.comesBack { note = Some "x", nested = Some None, free = Some Json.JNull, plain = Some "z" }
    ∧ Defaults.comesBack { note = Some "x", nested = Some (Some "y"), free = Some (Json.JBool True), plain = None }

test "missing keys are the defaults" :=
  (Json.decodeText "{}": Result Defaults Json.Error).map .parts
    == Ok (Some "none given", Some None, Some Json.JNull, None)

-- A parameter that isn't a type, and a fact about it.
@[json]
type Bounded (max: Nat) = { value: SafeNat, ok: value.value ≤ max }

test "a bound as a parameter" :=
  (Json.decodeText "{\"value\":4}": Result (Bounded 5) Json.Error).map Json.encodeText == Ok "{\"value\":4}"
    ∧ (Json.decodeText "{\"value\":6}": Result (Bounded 5) Json.Error).map Json.encodeText
      == Err (Mismatch [] "`Bounded` needs value.value ≤ max")

-- A default on a field that holds the type itself.
@[json]
type Shelf = {
  name: Text,
  above: Option Shelf := None,
  inside: List Shelf := [],
  rows: List (List Shelf) := []
}

test "defaults of fields that hold the type" :=
  let text := "{\"name\":\"a\",\"above\":null,\"inside\":[{\"name\":\"b\"}]}"
  (Json.decodeText text: Result Shelf Json.Error).map Json.encodeText
    == Ok
        "{\"name\":\"a\",\"above\":null,\"inside\":[{\"name\":\"b\",\"above\":null,\"inside\":[],\"rows\":[]}],\"rows\":[]}"

-- A field is a proof by what it is, not by naming another field: this one
-- is about the parameter alone, and reading decides it all the same.
@[json]
type Capped (max: Nat) = { value: SafeNat, sane: 0 < max }

test "a proof field that names no other field" :=
  (Json.decodeText "{\"value\":4}": Result (Capped 5) Json.Error).map Json.encodeText == Ok "{\"value\":4}"
    ∧ (Json.decodeText "{\"value\":4}": Result (Capped 0) Json.Error).map Json.encodeText
      == Err (Mismatch [] "`Capped` needs 0 < max")

-- An instance that holds the codec of a type marked further down.
interface Sent (a: Type) = { codec: Json.Codec a }

def codecOf [a: Type] [auto codec: Json.Codec a]: Json.Codec a := codec

instance Crate.sent: Sent Crate := { codec = (codecOf: Json.Codec Crate) }

@[json]
type Crate = { count: SafeNat }

test "an instance declared above the marked type it needs" := Json.encodeText ({ count = 3 }: Crate) == "{\"count\":3}"

-- A fact decided by an instance the file declares further down.
@[json]
type Stripes = { first: Colour, second: Colour, differ: first ≠ second }

@[json]
type Colour = | Red | Green

def Colour.isRed: Colour → Bool
  | Red => True
  | Green => False

def Colour.decide (x y: Colour): Decidable (x = y) := match x, y with
  | Red, Red => Decidable.yes byComputing
  | Green, Green => Decidable.yes byComputing
  | Red, Green => Decidable.no (equal => Bool.falseNotTrue (Eq.cong (colour => not colour.isRed) equal))
  | Green, Red => Decidable.no (equal => Bool.falseNotTrue (Eq.cong Colour.isRed equal))

instance Colour.instDecEq: DecEq Colour := { decide = Colour.decide }

test "a fact decided by an instance declared below the type" :=
  (Json.decodeText "{\"first\":{\"tag\":\"Red\"},\"second\":{\"tag\":\"Green\"}}": Result Stripes Json.Error).map
      Json.encodeText
    == Ok "{\"first\":{\"tag\":\"Red\"},\"second\":{\"tag\":\"Green\"}}"
    ∧ (Json.decodeText "{\"first\":{\"tag\":\"Red\"},\"second\":{\"tag\":\"Red\"}}": Result Stripes Json.Error).map
        Json.encodeText
      == Err (Mismatch [] "`Stripes` needs first ≠ second")

-- A field with the name of one of the type's parameters.
@[json]
type Box (value: Type) = { value: value, count: SafeNat }

test "a field named as a parameter" :=
  Json.encodeText ({ value = "a", count = 1 }: Box Text) == "{\"value\":\"a\",\"count\":1}"
    ∧ (Json.decodeText "{\"value\":\"a\",\"count\":1}": Result (Box Text) Json.Error).map Json.encodeText
      == Ok "{\"value\":\"a\",\"count\":1}"
