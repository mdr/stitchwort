import Described.Data (DNat, DInt, DText, DBool, DList, DCase)
import Described.Written (Bounded, Digits, Quoted, BoundedOrQuoted, DigitsOrQuoted, QuotedOrDigits)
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
import Described.Step (InField, AtItem)
import Json.Step (AtKey, AtIndex, AtEntry)
import Json.Error (Malformed, Mismatch)
import Json.Whole (Whole, Fraction, TooBig)

-- Conversion between JSON and a program's types, through their
-- descriptions (`Described`): `Json.Codec`, `Json.encode`, `Json.decode`.
--
-- How each shape is written:
--
-- - `SafeNat`, `SafeInt`: a number. Reading takes any whole number within
--   the bounds, also `1200.0` and `1.2e3`.
-- - `Json.digits`: a number of any size. Reading takes only digits: no
--   fraction, no exponent.
-- - `Json.text`: the digits in quotes. Reading takes only what is written.
-- - `Json.eitherSafeNat` and the others beside it: written as one of the
--   above, and read as a number or in quotes.
-- - `Json.seconds`, `Json.millis`: an `Instant` as a number since 1970.
-- - text, booleans, lists: themselves.
-- - `Instant`, `Date`: their standard text, `"2026-12-24T14:08:01Z"` and
--   `"2026-12-24"`.
-- - a type marked `@[json]` whose constructors all have no fields, and one
--   whose author gives it its `Spelling`'s codec (`Spelling.json`): the
--   value's word, `"owner"`. Reading takes the words and no other text,
--   unless a constructor is marked `@[json.other]`: that one holds any other
--   text, and is written as it.
-- - a map with text keys: an object.
-- - a record: an object of its fields. A field that is `None` is left out,
--   unless the field has a default: a missing key then means the default,
--   so `None` is written `null`. Reading skips keys the record doesn't
--   have, takes a missing field as its default or as `None`, and otherwise
--   refuses.
-- - a union: an object of the constructor's fields and one more entry, the
--   shape's `tag`, whose value is the constructor's tag. A type without a
--   field in any constructor is one if it names that key, `@[json.tag "kind"]`.
--   A constructor marked `@[json.other]` holds any tag that no other has: it
--   is an object of that tag alone, and reading one drops its other entries.
-- - an option outside a record: `null`, or the value. Where the value could
--   itself be `null` (an option of an option, or of free-form JSON) `Some x`
--   is the one-item list `[x]`, so that reading tells `Some None` from
--   `None`. An optional field holding such a value is written as the value,
--   `null` included, since its own `None` is the missing key. With a default
--   as well, the missing key is taken too, and the field is written as an
--   option outside a record: `null`, or `[x]`.
-- - an option of a type whose codec is by hand over free-form JSON
--   (`Json.Codec.via` with `Json` as the form underneath): `null` is `None`
--   everywhere, as for any type. A codec that itself writes `null` for a
--   value has it written `[null]` there, and `[null]` as `[[null]]`, so that
--   the value is told from `None`; whatever else it writes is unchanged.
-- - `Json`: itself.

--| The promise that values of `a` can be written as JSON and read back: an
--| instance holds the description of `a` that [`Json.encode`] and
--| [`Json.decode`] work from. The library gives instances for text,
--| booleans, `SafeNat`, `SafeInt`, `Instant`, `Date`, lists, options, maps
--| with text or number keys and `Json`. A function has none, and neither has a plain `Nat` or `Int`
--| ([`Json.digits`] says why).
--|
--| A program's own type has one where it gives one. For a record:
--|
--|   import Std (Described, Json, SafeNat)
--|   import Std.Described.Data (DCase)
--|   import Std.Described.Shape (SRecord)
--|
--|   type Booking = { postcode: Text, grams: SafeNat }
--|
--|   instance Booking.json: Json.Codec Booking := {
--|     described = {
--|       shape = SRecord "Booking" [
--|         { name = "postcode", shape = Json.shapeOf Text },
--|         { name = "grams", shape = Json.shapeOf SafeNat }
--|       ],
--|       toData = booking => DCase 0 [Json.dataOf booking.postcode, Json.dataOf booking.grams],
--|       fromData = match
--|         | DCase 0 [postcode, grams] =>
--|           (Json.valueOf postcode).flatMap (postcode =>
--|             (Json.valueOf grams).map (grams => { postcode, grams }))
--|         | _ => Described.notA "Booking"
--|     }
--|   }
--|
--| A union is `SUnion "Name" "tag" [{ tag = "Leaf", fields = […] }, …]`,
--| with `DCase index` for its constructor number `index`. A type that
--| refers to itself writes `SRef "Name"` there, and converts its lists with
--| helper functions of its own (the tests in `Json/Tests` have one).
interface Json.Codec (a: Type) = { described: Described a }

--| The JSON shape of a type with a codec.
def Json.shapeOf (a: Type) [auto codec: Json.Codec a]: Described.Shape := codec.described.shape

--| A value's data, by its type's codec.
def Json.dataOf [auto codec: Json.Codec a] (value: a): Described.Data := codec.described.toData value

--| The value some data describes, by its type's codec.
def Json.valueOf [auto codec: Json.Codec a] (data: Described.Data): Result a Described.Refusal :=
  codec.described.fromData data

-- Writing data

--| Whether JSON for this shape may be `null`: an option, or free-form JSON.
--| Also so of an option whose `null` is refused (`SNotNull`), which is
--| written as an option is. Not of JSON that a codec by hand reads
--| (`SByHand SAny`): an option there keeps `null` for its own `None`
--| ([`Json.asSome`]).
def Json.nullable: (shape: Described.Shape) → Bool
  | SOption _ => True
  | SNotNull _ => True
  | SAny => True
  | SByHand SAny => False
  | SByHand item => Json.nullable item
  | _ => False

--| Whether the shape is JSON that a codec by hand reads for itself.
def Json.ownJson: (shape: Described.Shape) → Bool
  | SByHand SAny => True
  | SByHand item => Json.ownJson item
  | _ => False

--| Whether the JSON is `null`, or `null` in lists of one, `[null]` and
--| `[[null]]`: the values whose place in an option is one list further in
--| ([`Json.asSome`]).
def Json.nullInLists: (json: Json) → Bool
  | JNull => True
  | JList [item] => Json.nullInLists item
  | _ => False

--| The JSON of `Some x` in an option that isn't a list of one, from `x`'s
--| own, `json`. It is the same, unless a codec by hand wrote it
--| (`SByHand SAny`): one may write `null` for a value, and `null` is the
--| option's `None`. That value is then `[null]`, and so what the codec
--| writes as `[null]` is `[[null]]`, and all other JSON is left as it is.
@[noReceiver]
def Json.asSome (item: Described.Shape) (json: Json): Json :=
  if Json.ownJson item && Json.nullInLists json then JList [json] else json

--| Free-form JSON as data: `null` is `DCase 0 []`, a number is `DCase 1` of
--| its digits and exponent, an object is `DCase 2` of its entries, each
--| `DCase 0 [DText key, value]`; booleans, text and lists are themselves.
def Json.toAny: (json: Json) → Described.Data
  | JNull => DCase 0 []
  | JBool bool => DBool bool
  | JNumber number => DCase 1 [DInt number.digits, DInt number.exponent]
  | JText text => DText text
  | JList items => DList (Json.toAnyItems items)
  | JObject fields => DCase 2 (Json.toAnyFields fields)

def Json.toAnyItems: (items: List Json) → List Described.Data
  | [] => []
  | [item, ..rest] => [Json.toAny item, ..Json.toAnyItems rest]

def Json.toAnyFields: (fields: List (Text, Json)) → List Described.Data
  | [] => []
  | [(key, value), ..rest] => [DCase 0 [DText key, Json.toAny value], ..Json.toAnyFields rest]

--| The free-form JSON that [`Json.toAny`] made this data from; `null` for
--| data it never makes.
def Json.ofAny: (data: Described.Data) → Json
  | DCase 0 [] => JNull
  | DBool bool => JBool bool
  | DCase 1 [DInt digits, DInt exponent] => JNumber { digits, exponent }
  | DText text => JText text
  | DList items => JList (Json.ofAnyItems items)
  | DCase 2 entries => JObject (Json.ofAnyFields entries)
  | _ => JNull

def Json.ofAnyItems: (items: List Described.Data) → List Json
  | [] => []
  | [item, ..rest] => [Json.ofAny item, ..Json.ofAnyItems rest]

def Json.ofAnyFields: (entries: List Described.Data) → List (Text, Json)
  | [] => []
  | [DCase 0 [DText key, value], ..rest] => [(key, Json.ofAny value), ..Json.ofAnyFields rest]
  | [_, ..rest] => Json.ofAnyFields rest

--| The JSON for `data` of this `shape`, which is inside the shapes in
--| `scope`. Data that isn't of the shape is written as `null`; a
--| description's `toData` never makes such data.
@[noReceiver]
def Json.ofData (scope: Described.Scope): (shape: Described.Shape) → (data: Described.Data) → Json
  | SNat (Quoted | QuotedOrDigits), DNat number => JText number.toText
  | SNat _, DNat number => Json.nat number
  | SInt (Quoted | QuotedOrDigits), DInt number => JText number.toText
  | SInt _, DInt number => Json.int number
  | SCount _ _, DInt number => Json.int number
  | SText, DText text => JText text
  | SFormatted _, DText text => JText text
  | SWords _ _, DText text => JText text
  | SOpenWords _ _, DText text => JText text
  | SBool, DBool bool => JBool bool
  | SList item, DList items => JList (Json.ofItems scope (scope.resolve item) items)
  | SOption _, DCase 0 [] => JNull
  | SOption item, DCase 1 [value] =>
    if Json.nullable item then JList [Json.ofData scope item value]
    else Json.asSome item (Json.ofData scope (scope.resolve item) value)
  | SNotNull item, data => Json.ofData scope item data
  | SByHand item, data => Json.ofData scope item data
  | SMap _ item, DList entries => JObject (Json.ofEntries scope (scope.resolve item) entries)
  | SRecord name fields, DCase 0 values => JObject (Json.ofFields (scope.inside (SRecord name fields)) fields values)
  | SUnion name tag alts, DCase index values =>
    match alts.get index with
      | Some alt =>
        let entries := Json.ofFields (scope.inside (SUnion name tag alts)) alt.fields values
        -- The constructor for unknown tags has its tag among its fields.
        if alt.keepsTag tag then JObject entries else JObject [(tag, JText alt.tag), ..entries]
      | None => JNull
  | SAny, data => Json.ofAny data
  | _, _ => JNull

@[noReceiver]
def Json.ofItems (scope: Described.Scope) (item: Described.Shape): (items: List Described.Data) → List Json
  | [] => []
  | [value, ..rest] => [Json.ofData scope item value, ..Json.ofItems scope item rest]

@[noReceiver]
def Json.ofEntries (scope: Described.Scope) (item: Described.Shape): (entries: List Described.Data) → List (Text, Json)
  | [] => []
  | [DCase 0 [DText key, value], ..rest] => [(key, Json.ofData scope item value), ..Json.ofEntries scope item rest]
  | [_, ..rest] => Json.ofEntries scope item rest

--| Whether a field's JSON is that of an option outside a record, `null` or
--| `[x]`: it has a default, which a missing key means, and its value could
--| itself be `null`, so neither is left to mean `None`.
def Json.boxed (field: Described.Field): Bool := match field.default, field.shape with
  | Some _, SOption item => Json.nullable item
  | _, _ => False

--| The entries for a record's or constructor's fields. A field that is
--| `None` has no entry, or `null` where the field has a default, which no
--| entry would mean; one that is `Some x` has `x`'s JSON.
@[noReceiver]
def Json.ofFields (scope: Described.Scope):
    (fields: List Described.Field) → (values: List Described.Data) → List (Text, Json)
  | [field, ..fields], [value, ..values] =>
    match field.shape, value with
      | SOption _, DCase 0 [] =>
        match field.default with
          | None => Json.ofFields scope fields values
          | Some _ => [(field.name, JNull), ..Json.ofFields scope fields values]
      | SOption item, DCase 1 [inner] =>
        if Json.boxed field then
          [(field.name, JList [Json.ofData scope item inner]), ..Json.ofFields scope fields values]
        else
          [
            (field.name, Json.asSome item (Json.ofData scope (scope.resolve item) inner)),
            ..Json.ofFields scope fields values
          ]
      | shape, _ => [(field.name, Json.ofData scope (scope.resolve shape) value), ..Json.ofFields scope fields values]
  | _, _ => []

-- Reading data

--| The reason that `json` isn't the `expected` that was needed. A log shows
--| of `json` only whether it was `null` or a text.
@[noReceiver]
def Json.notThat (expected: Text) (json: Json): Described.Reason :=
  let instead := match json with
    | JNull => "null"
    | JText _ => "\"***\""
    | _ => "***"
  Described.Reason.quoting json.brief (instead := instead) (found => "expected ${expected}, found ${found}")

--| The refusal of `json` where `expected` was needed, at the value itself.
@[noReceiver]
def Json.mismatch (expected: Text) (json: Json): Result a Json.Error := Err (Mismatch [] (Json.notThat expected json))

--| The refusal of an object that has no entry `name`, which the type needs.
def Json.missing (name: Text): Result a Json.Error :=
  Err (Mismatch [] (Described.Reason.own "missing field ${Json.quote name}"))

--| What the text of an `Instant` is, for a message.
def Json.momentForm: Text := "a moment such as \"2026-12-24T14:08:01Z\""

--| What the text of a `Date` is, for a message.
def Json.dayForm: Text := "a day such as \"2026-12-24\""

--| A `Nat` from its JSON, in the one form `written` says.
@[noReceiver]
def Json.toNatOnly (written: Described.Written) (json: Json): Result Described.Data Json.Error :=
  match written, json with
    | Bounded, JNumber number =>
      match number.whole with
        | Whole (OfNat value) => Ok (DNat value)
        | Fraction => Json.mismatch "a whole number" json
        | _ => Json.mismatch "a whole number from 0 to 9007199254740991" json
    | Digits, JNumber { digits = OfNat value, exponent } =>
      if exponent == 0 then Ok (DNat value) else Json.mismatch "a whole number written out in full" json
    | Digits, JNumber _ => Json.mismatch "a whole number of 0 or more" json
    | Quoted, JText text =>
      match text.toNat with
        | Some value => if value.toText == text then Ok (DNat value) else Json.mismatch "a whole number in quotes" json
        | None => Json.mismatch "a whole number in quotes" json
    | Quoted, _ => Json.mismatch "a whole number in quotes" json
    | _, _ => Json.mismatch "a whole number" json

--| An `Int` from its JSON, in the one form `written` says.
@[noReceiver]
def Json.toIntOnly (written: Described.Written) (json: Json): Result Described.Data Json.Error :=
  match written, json with
    | Bounded, JNumber number =>
      match number.whole with
        | Whole value => Ok (DInt value)
        | Fraction => Json.mismatch "a whole number" json
        | TooBig => Json.mismatch "a whole number from -9007199254740991 to 9007199254740991" json
    | Digits, JNumber number =>
      if number.exponent == 0 then Ok (DInt number.digits) else Json.mismatch "a whole number written out in full" json
    | Quoted, JText text =>
      match text.toInt with
        | Some value => if value.toText == text then Ok (DInt value) else Json.mismatch "a whole number in quotes" json
        | None => Json.mismatch "a whole number in quotes" json
    | Quoted, _ => Json.mismatch "a whole number in quotes" json
    | _, _ => Json.mismatch "a whole number" json

--| A whole number that may be in quotes or not: `number` is what the JSON
--| is as a number, and `quoted` as one in quotes.
@[noReceiver]
def Json.eitherWay (number quoted: Result Described.Data Json.Error) (json: Json): Result Described.Data Json.Error :=
  match json with
    | JNumber _ => number
    | _ =>
      match quoted with
        | Ok value => Ok value
        | Err _ => Json.mismatch "a whole number, in quotes or not" json

--| A `Nat` from its JSON, written as `written` says.
@[noReceiver]
def Json.toNat (written: Described.Written) (json: Json): Result Described.Data Json.Error := match written with
  | BoundedOrQuoted => Json.eitherWay (Json.toNatOnly Bounded json) (Json.toNatOnly Quoted json) json
  | DigitsOrQuoted | QuotedOrDigits => Json.eitherWay (Json.toNatOnly Digits json) (Json.toNatOnly Quoted json) json
  | only => Json.toNatOnly only json

--| An `Int` from its JSON, written as `written` says.
@[noReceiver]
def Json.toInt (written: Described.Written) (json: Json): Result Described.Data Json.Error := match written with
  | BoundedOrQuoted => Json.eitherWay (Json.toIntOnly Bounded json) (Json.toIntOnly Quoted json) json
  | DigitsOrQuoted | QuotedOrDigits => Json.eitherWay (Json.toIntOnly Digits json) (Json.toIntOnly Quoted json) json
  | only => Json.toIntOnly only json

--| A number that counts `unit` from its JSON: a whole one, written out in
--| full.
@[noReceiver]
def Json.toCount (unit: Text) (json: Json): Result Described.Data Json.Error := match json with
  | JNumber { digits, exponent } =>
    if exponent == 0 then Ok (DInt digits) else Json.mismatch "a whole number of ${unit}" json
  | _ => Json.mismatch "a whole number of ${unit}" json

--| What JSON a shape needs, for a message.
def Json.expects: (shape: Described.Shape) → Text
  | SNat _ => "a whole number"
  | SInt _ => "a whole number"
  | SCount unit _ => "a whole number of ${unit}"
  | SText => "text"
  | SFormatted "date-time" => Json.momentForm
  | SFormatted "date" => Json.dayForm
  | SFormatted _ => "text"
  | SWords _ words => Spelling.listed words
  | SOpenWords _ _ => "text"
  | SBool => "true or false"
  | SList _ => "a list"
  | SRef _ => "an object"
  | SAny => "any JSON"
  | SOption _ => "a value or null"
  | SByHand item => Json.expects item
  | _ => "an object"

--| The constructor written with this tag, under the union's tag key `key`,
--| and its number.
def Json.altNamed (key tag: Text) (index: Nat): (alts: List Described.Alt) → Option (Nat, Described.Alt)
  | [] => None
  | [alt, ..rest] => if alt.writtenAs key tag then Some (index, alt) else Json.altNamed key tag (index + 1) rest

--| The constructor for unknown tags, under the union's tag key `key`, and
--| its number.
def Json.altKeeping (key: Text) (index: Nat): (alts: List Described.Alt) → Option (Nat, Described.Alt)
  | [] => None
  | [alt, ..rest] => if alt.keepsTag key then Some (index, alt) else Json.altKeeping key (index + 1) rest

--| The constructor that an object whose entry `key` is `tag` is read as,
--| and its number: the one with this tag, or else the one for unknown tags.
def Json.altFor (key tag: Text) (alts: List Described.Alt): Option (Nat, Described.Alt) :=
  match Json.altNamed key tag 0 alts with
    | Some found => Some found
    | None => Json.altKeeping key 0 alts

--| `None` as data, and `Some` of some data.
def Json.noneData: Described.Data := DCase 0 []

def Json.someData (value: Described.Data): Described.Data := DCase 1 [value]

--| The fields' data in declared order, from the entries that were read. A
--| field with no entry takes its default, or is `None` if it is an option;
--| any other is refused as missing.
def Json.inOrder (found: List (Text, Described.Data)):
    (fields: List Described.Field) → Result (List Described.Data) Json.Error
  | [] => Ok []
  | [field, ..rest] =>
    let value: Result Described.Data Json.Error := match found.lookup field.name, field.default, field.shape with
      | Some value, _, _ => Ok value
      | None, Some default, _ => Ok default
      | None, None, SOption _ => Ok Json.noneData
      | None, None, _ => Json.missing field.name
    match value, Json.inOrder found rest with
      | Ok value, Ok values => Ok [value, ..values]
      | Err error, _ => Err error
      | _, Err error => Err error

--| The data of this `shape` that `json` writes, or the first thing wrong
--| with it, with the path to it. `scope` holds the shapes this one is
--| inside. See the top of this file for how each shape is written.
@[noReceiver]
def Json.toData (scope: Described.Scope): (shape: Described.Shape) → (json: Json) → Result Described.Data Json.Error
  | SNat written, json => Json.toNat written json
  | SInt written, json => Json.toInt written json
  | SCount unit _, json => Json.toCount unit json
  | SText, JText text => Ok (DText text)
  | SFormatted _, JText text => Ok (DText text)
  | SWords _ _, JText text => Ok (DText text)
  | SOpenWords _ _, JText text => Ok (DText text)
  | SBool, JBool bool => Ok (DBool bool)
  | SList item, JList items => (Json.toItems scope (scope.resolve item) 0 items).map DList
  | SOption _, JNull => Ok Json.noneData
  | SOption (SOption item), JList [value] => (Json.toData scope (SOption item) value).map Json.someData
  | SOption (SOption _), json => Json.mismatch "null or a list of one item" json
  | SOption (SNotNull item), JList [value] => (Json.toData scope (SNotNull item) value).map Json.someData
  | SOption (SNotNull _), json => Json.mismatch "null or a list of one item" json
  | SOption SAny, JList [value] => Ok (Json.someData (Json.toAny value))
  | SOption SAny, json => Json.mismatch "null or a list of one item" json
  | SOption (SByHand item), json =>
    if Json.nullable (SByHand item) then
      match json with
        | JList [value] => (Json.toData scope (SByHand item) value).map Json.someData
        | _ => Json.mismatch "null or a list of one item" json
    else
      -- Undoes `Json.asSome`.
      let read := match json with
        | JList [inner] =>
          if Json.ownJson (SByHand item) && Json.nullInLists inner then Json.toData scope item inner
          else Json.toData scope item json
        | _ => Json.toData scope item json
      read.map Json.someData
  | SOption (SRef name), JObject entries => (Json.toObject scope (scope.resolve (SRef name)) entries).map Json.someData
  | SOption (SRef _), json => Json.mismatch "an object or null" json
  | SOption item, json => (Json.toData scope item json).map Json.someData
  | SNotNull item, json => Json.toData scope item json
  | SByHand item, json => Json.toData scope item json
  | SMap _ item, JObject entries => (Json.toEntries scope (scope.resolve item) entries).map DList
  | SRecord name fields, JObject entries => Json.toObject scope (SRecord name fields) entries
  | SUnion name tag alts, JObject entries => Json.toObject scope (SUnion name tag alts) entries
  | SAny, json => Ok (Json.toAny json)
  | SRef name, _ => Err (Mismatch [] (Described.Reason.own "a reference to ${name}, which nothing encloses"))
  | shape, json => Json.mismatch (Json.expects shape) json

--| The data of a record or union from an object's entries.
@[noReceiver]
def Json.toObject (scope: Described.Scope) (shape: Described.Shape) (entries: List (Text, Json)):
    Result Described.Data Json.Error :=
  match shape with
    | SRecord _ fields =>
      (Json.toFound (scope.inside shape) fields entries).flatMap (found => Json.inOrder found fields)
        |> .map (Described.fieldsData 0)
    | SUnion _ tag alts =>
      match entries.lookup tag with
        | None => Json.missing tag
        | Some (JText case) =>
          match Json.altFor tag case alts with
            | None =>
              let known := alts.map (alt => Json.quote alt.tag) |> .joinWith " or "
              Err
                (Mismatch
                  [AtKey tag]
                  (Described.Reason.quoting (Json.quote case) (instead := "\"***\"") (case =>
                    "no case ${case}: expected ${known}")))
            | Some (index, alt) =>
              if alt.keepsTag tag then Ok (DCase index [DText case])
              else
                (Json.toFound (scope.inside shape) alt.fields entries).flatMap (found => Json.inOrder found alt.fields)
                  |> .map (Described.fieldsData index)
        | Some other => (Json.mismatch "text" other).mapError (error => error.under (AtKey tag))
    | _ => Err (Mismatch [] (Described.Reason.own "a reference to a shape that is no record or union"))

@[noReceiver]
def Json.toItems (scope: Described.Scope) (item: Described.Shape) (index: Nat):
    (items: List Json) → Result (List Described.Data) Json.Error
  | [] => Ok []
  | [json, ..rest] =>
    match Json.toData scope item json with
      | Err error => Err (error.under (AtIndex index))
      | Ok value => (Json.toItems scope item (index + 1) rest).map (values => [value, ..values])

@[noReceiver]
def Json.toEntries (scope: Described.Scope) (item: Described.Shape):
    (entries: List (Text, Json)) → Result (List Described.Data) Json.Error
  | [] => Ok []
  | [(key, json), ..rest] =>
    match Json.toData scope item json with
      | Err error => Err (error.under (AtEntry key))
      | Ok value => (Json.toEntries scope item rest).map (values => [DCase 0 [DText key, value], ..values])

--| The data of each entry that is one of `fields`, by key; other entries
--| are skipped.
@[noReceiver]
def Json.toFound (scope: Described.Scope) (fields: List Described.Field):
    (entries: List (Text, Json)) → Result (List (Text, Described.Data)) Json.Error
  | [] => Ok []
  | [(key, json), ..rest] =>
    match fields.find (field => field.name == key) with
      | None => Json.toFound scope fields rest
      | Some field =>
        let value :=
          if Json.boxed field then Json.toData scope field.shape json
          else
            match field.shape, json with
              | SOption (SOption item), _ => (Json.toData scope (SOption item) json).map Json.someData
              | SOption (SNotNull item), _ => (Json.toData scope (SNotNull item) json).map Json.someData
              | SOption SAny, _ => Ok (Json.someData (Json.toAny json))
              | SOption (SByHand item), _ =>
                if Json.nullable (SByHand item) then (Json.toData scope (SByHand item) json).map Json.someData
                else Json.toData scope (SOption (SByHand item)) json
              | SOption _, JNull => Ok Json.noneData
              | SOption item, _ => (Json.toData scope (scope.resolve item) json).map Json.someData
              | shape, _ => Json.toData scope (scope.resolve shape) json
        match value with
          | Err error => Err (error.under (AtKey key))
          | Ok value => (Json.toFound scope fields rest).map (found => [(key, value), ..found])

-- The interface's functions

--| A step into data as the step into its JSON: a field is the key it is
--| written under, an item its index.
def Json.Step.of: (step: Described.Step) → Json.Step
  | InField name => AtKey name
  | AtItem index => AtIndex index
  | Described.Step.AtEntry key => AtEntry key

--| A step into JSON as the step into data that [`Json.Step.of`] makes it
--| from.
def Json.Step.inData: (step: Json.Step) → Described.Step
  | AtKey name => InField name
  | AtIndex index => AtItem index
  | AtEntry key => Described.Step.AtEntry key

--| The error as a description's refusal, with its path and its reason: where
--| a description reads JSON for itself. [`Json.decode`] makes the same error
--| of it again, but for JSON text inside JSON that is `Malformed`, whose line
--| and column are then in the words.
def Json.Error.refusal (error: Json.Error): Described.Refusal := match error with
  | Malformed line column { full, shown } =>
    let at := (words: Text) => "line ${line}, column ${column}: ${words}"
    Described.Refusal.of { full = at full, shown = at shown }
  | Mismatch path problem => { path = path.map Json.Step.inData, problem }

--| The value as JSON, by its type's codec.
def Json.encode [auto codec: Json.Codec a] (value: a): Json :=
  Json.ofData Described.Scope.empty codec.described.shape (codec.described.toData value)

--| The value some JSON writes, by its type's codec, or the first thing
--| wrong with it: `error.message` is `parcel.weight: expected a whole
--| number, found "ten"`. Keys a record doesn't have are skipped. Reading
--| what [`Json.encode`] wrote gives the value back.
def Json.decode [auto codec: Json.Codec a] (json: Json): Result a Json.Error :=
  (Json.toData Described.Scope.empty codec.described.shape json).flatMap (data =>
    (codec.described.fromData data).mapError (refusal => Mismatch (refusal.path.map Json.Step.of) refusal.problem))

--| The value as JSON text: [`Json.encode`], then [`Json.toText`].
def Json.encodeText [auto codec: Json.Codec a] (value: a): Text := (Json.encode value).toText

--| The value some JSON text writes: [`Json.parse`], then [`Json.decode`].
def Json.decodeText [auto codec: Json.Codec a] (text: Text): Result a Json.Error :=
  (Json.parse text).flatMap Json.decode

--| Whether free-form JSON (`SAny`) is somewhere in the shape, where no codec
--| by hand is said to read it already (`SByHand`).
def Json.holdsFree: (shape: Described.Shape) → Bool
  | SAny => True
  | SList item => Json.holdsFree item
  | SOption item => Json.holdsFree item
  | SNotNull item => Json.holdsFree item
  | SMap _ item => Json.holdsFree item
  | SRecord _ fields => Json.fieldsHoldFree fields
  | SUnion _ _ alts => Json.altsHoldFree alts
  | _ => False

--| [`Json.holdsFree`] of any field's shape.
def Json.fieldsHoldFree: (fields: List Described.Field) → Bool
  | [] => False
  | [{ shape, .. }, ..rest] => Json.holdsFree shape || Json.fieldsHoldFree rest

--| [`Json.holdsFree`] of any constructor's fields.
def Json.altsHoldFree: (alts: List Described.Alt) → Bool
  | [] => False
  | [{ fields, .. }, ..rest] => Json.fieldsHoldFree fields || Json.altsHoldFree rest

--| The shape of a codec by hand over one of this `shape`: the same, and
--| said to be by hand (`SByHand`) if there is free-form JSON in it. What
--| the hand reads of that JSON the shape can't tell, which
--| [`Json.unread`] says, and an option's `null` is its `None`
--| ([`Json.asSome`]).
def Json.byHand (shape: Described.Shape): Described.Shape := if Json.holdsFree shape then SByHand shape else shape

--| A codec for `a` from one for `b`: a value is written as `to` of it, and
--| read by reading a `b` and giving it to `from`, which may refuse. `from
--| (to x)` should be `Ok x`. "A timestamp is its text in JSON" is
--| `Json.Codec.via Timestamp.toText Timestamp.parse`. The words of a
--| refusal by `from` may quote the value, so [`Json.Error.message`] has
--| them and [`Json.Error.shown`] doesn't: a log says only `refused by the
--| type's own check`. With [`Json.Codec.viaExplained`] it says more.
def Json.Codec.via [auto inner: Json.Codec b] (to: a → b) (from: b → Result a Text): Json.Codec a := {
  described = {
    shape = Json.byHand inner.described.shape,
    toData = value => inner.described.toData (to value),
    fromData = data =>
      (inner.described.fromData data).flatMap (value =>
        (from value).mapError (why => Described.Refusal.of (Described.Reason.hidden why)))
  }
}

--| [`Json.Codec.via`] for a `from` that refuses with a [`Json.Error`], whose
--| words a log can show. What a [`Json.decode`] in it gives is passed on as
--| it is, and keeps its path and its reason. For a refusal of its own there
--| is `Json.mismatch "an amount such as \"10.99\"" json`, which says what was
--| found to whoever sent it and not to a log, and
--| [`Json.Error.own`], [`Json.Error.quoting`] and [`Json.Error.hidden`]. A
--| customer that is its id, or an object with the id in it:
--|
--| ```stitchwort
--|   import Std (Json, Option, Result, Text)
--|
--|   type CustomerId = new Text
--|
--|   @[json]
--|   type HasId = { id: Text }
--|
--|   instance CustomerId.json: Json.Codec CustomerId :=
--|     Json.Codec.viaExplained (customer => Json.JText customer.value) (match
--|       | Json.JText id => Ok (CustomerId id)
--|       | json => (Json.decode json: Result HasId Json.Error).map (found => CustomerId found.id))
--|
--|   @[json]
--|   type Charge = { customer: Option CustomerId }
--|
--|   test "a log says what is wrong, and where" :=
--|     (Json.decodeText "{\"customer\":{\"id\":7}}": Result Charge Json.Error).mapError (.shown)
--|       == Err "customer.id: expected text, found ***"
--| ```
def Json.Codec.viaExplained [auto inner: Json.Codec b] (to: a → b) (from: b → Result a Json.Error): Json.Codec a := {
  described = {
    shape = Json.byHand inner.described.shape,
    toData = value => inner.described.toData (to value),
    fromData = data => (inner.described.fromData data).flatMap (value => (from value).mapError Json.Error.refusal)
  }
}

-- Words

--| Why a text that is none of the words is refused.
def Json.notWord (words: List Text) (text: Text): Described.Refusal :=
  Described.Refusal.of (Json.notThat (Spelling.listed words) (JText text))

--| The value whose word the data is, where `words` has each word with its
--| value. `@[json]` on a type whose constructors have no fields reads by it.
@[noReceiver]
def Json.readWord (words: List (Text, a)) (data: Described.Data): Result a Described.Refusal := match data with
  | DText text =>
    match words.lookup text with
      | Some value => Ok value
      | None => Err (Json.notWord (words.map Pair.fst) text)
  | _ => Described.notA "one of ${Spelling.listed (words.map Pair.fst)}"

--| [`Json.readWord`] for a list of words that may grow: a text that is
--| none of them is the value `other` makes of it.
@[noReceiver]
def Json.readOpenWord (other: Text → a) (words: List (Text, a)) (data: Described.Data): Result a Described.Refusal :=
  match data with
    | DText text => Ok ((words.lookup text).getOrElse (other text))
    | _ => Described.notA "text"

-- The outline

--| Whether a type inside the shape is written as `name`, meaning the type
--| of that name around it (`SRef`): not one inside another type called
--| `name`, which means that one.
def Json.refersTo (name: Text): (shape: Described.Shape) → Bool
  | SRef other => other == name
  | SList item => Json.refersTo name item
  | SOption item => Json.refersTo name item
  | SNotNull item => Json.refersTo name item
  | SByHand item => Json.refersTo name item
  | SMap _ item => Json.refersTo name item
  | SOpenWords _ _ => False
  | SCount _ _ => False
  | SRecord other fields => other != name && Json.refersToInFields name fields
  | SUnion other _ alts => other != name && Json.refersToInAlts name alts
  | _ => False

def Json.refersToInFields (name: Text): (fields: List Described.Field) → Bool
  | [] => False
  | [{ name = _, shape, default = _ }, ..rest] => Json.refersTo name shape || Json.refersToInFields name rest

def Json.refersToInAlts (name: Text): (alts: List Described.Alt) → Bool
  | [] => False
  | [{ tag = _, fields }, ..rest] => Json.refersToInFields name fields || Json.refersToInAlts name rest

--| Whether the outline gives a type its name, `Tree = …`: when something
--| inside it is written as that name.
def Json.isNamed: (shape: Described.Shape) → Bool
  | SRecord name fields => Json.refersToInFields name fields
  | SUnion name _ alts => Json.refersToInAlts name alts
  | SByHand item => Json.isNamed item
  | _ => False

--| The outline `text` of a shape, where something is written before or
--| after it: in brackets if it begins with a name, or is a choice of words.
def Json.bracketed (shape: Described.Shape) (text: Text): Text := match shape with
  | SWords _ [_, _, .._] => "(${text})"
  | SOpenWords _ [_, .._] => "(${text})"
  | SNat (BoundedOrQuoted | DigitsOrQuoted | QuotedOrDigits) => "(${text})"
  | SInt (BoundedOrQuoted | DigitsOrQuoted | QuotedOrDigits) => "(${text})"
  | SNotNull (SOption item) => if Json.nullable item then text else Json.bracketed item text
  | SByHand item => Json.bracketed item text
  | _ => if Json.isNamed shape then "(${text})" else text

--| A shape's JSON form as text; see [`Json.outline`].
def Json.outlineOf: (shape: Described.Shape) → Text
  | SNat Bounded => "SafeNat"
  | SNat Digits => "Nat"
  | SNat Quoted => "\"Nat\""
  | SInt Bounded => "SafeInt"
  | SInt Digits => "Int"
  | SInt Quoted => "\"Int\""
  | SNat BoundedOrQuoted => "SafeNat | \"SafeNat\""
  | SNat DigitsOrQuoted => "Nat | \"Nat\""
  | SNat QuotedOrDigits => "\"Nat\" | Nat"
  | SInt BoundedOrQuoted => "SafeInt | \"SafeInt\""
  | SInt DigitsOrQuoted => "Int | \"Int\""
  | SInt QuotedOrDigits => "\"Int\" | Int"
  | SCount unit _ => "Int(${unit})"
  | SText => "Text"
  | SFormatted format => "Text(${format})"
  | SWords _ words => words.map Json.quote |> .joinWith " | "
  | SOpenWords _ words => words.map Json.quote ++ ["Text"] |> .joinWith " | "
  | SBool => "Bool"
  | SList item => "[${Json.outlineOf item}]"
  -- In a list of one where it may itself be `null`, as it is written.
  | SOption item =>
    if Json.nullable item then "[${Json.outlineOf item}]?" else "${Json.bracketed item (Json.outlineOf item)}?"
  -- `null` is refused: the option's item, in the list of one it is written in where it may itself be `null`.
  | SNotNull (SOption item) => if Json.nullable item then "[${Json.outlineOf item}]" else Json.outlineOf item
  | SNotNull item => Json.outlineOf item
  | SByHand item => Json.outlineOf item
  | SMap keys item => "{${Json.bracketed keys (Json.outlineOf keys)}: ${Json.bracketed item (Json.outlineOf item)}}"
  | SRecord name fields =>
    let label := if Json.refersToInFields name fields then "${name} = " else ""
    "${label}{${Json.outlineOfFields fields |> .joinWith ", "}}"
  | SUnion name tag alts =>
    let label := if Json.refersToInAlts name alts then "${name} = " else ""
    "${label}${Json.outlineOfAlts tag alts |> .joinWith " | "}"
  | SRef name => name
  | SAny => "Json"

def Json.outlineOfFields: (fields: List Described.Field) → List Text
  | [] => []
  | [{ name, shape = SOption item, default }, ..rest] =>
    let text := Json.outlineOf item
    let shown := if Json.boxed { name, shape = SOption item, default } then "[${text}]?" else Json.bracketed item text
    ["${name}?: ${shown}", ..Json.outlineOfFields rest]
  | [{ name, shape, default = Some _ }, ..rest] =>
    ["${name}?: ${Json.bracketed shape (Json.outlineOf shape)}", ..Json.outlineOfFields rest]
  | [{ name, shape, default = None }, ..rest] =>
    ["${name}: ${Json.bracketed shape (Json.outlineOf shape)}", ..Json.outlineOfFields rest]

def Json.outlineOfAlts (key: Text): (alts: List Described.Alt) → List Text
  | [] => []
  | [{ tag, fields = [] }, ..rest] => [tag, ..Json.outlineOfAlts key rest]
  | [{ tag, fields }, ..rest] =>
    let shown := if Described.Alt.keepsTag { tag, fields } key then "_" else tag
    ["${shown} {${Json.outlineOfFields fields |> .joinWith ", "}}", ..Json.outlineOfAlts key rest]

--| The JSON form of a type as one line of text, for a test that pins it:
--|
--|   test "Booking's JSON" := Json.outline Booking == "{postcode: Text, grams: SafeNat}"
--|
--| so that renaming a field, which changes what callers must send, fails a
--| test that says what they were promised. A record is `{name: T, …}`, with
--| `name?: T` for a field that may be left out; a union is its
--| constructors, `Leaf {weight: SafeNat} | Node {…}`, each an object that
--| also has the tag; a list is `[T]`, an option outside a record `T?`,
--| or `[T]?` where the item may itself be `null` and so is in a list of
--| one; a map `{Text: T}`, with the words or `"Nat"` in place of `Text` where its
--| keys are those; `"Nat"` is a number in quotes, `Nat | "Nat"` one that is
--| read in quotes or not and written as the first, `Int(seconds since 1970)`
--| a number that counts something, and `"on" | "off"` one of
--| the words of a type without fields, to which `| Text` is added where
--| any other text is kept (`@[json.other]`). In a union, `_ {kind: Text}`
--| is the constructor that keeps any other tag. A type inside itself is
--| its name, and the part of the outline that the name means begins with
--| it: `Tree = Leaf {weight: SafeNat} | Node {children: [Tree]}`.
def Json.outline (a: Type) [auto codec: Json.Codec a]: Text := Json.outlineOf codec.described.shape

-- The library's instances

--| Text is a JSON string.
instance Text.instJsonCodec: Json.Codec Text := { described = Described.text }

--| A boolean is `true` or `false`.
instance Bool.instJsonCodec: Json.Codec Bool := { described = Described.bool }

--| A `SafeNat` is a JSON number, exact for every reader that keeps at
--| least a 64-bit float (RFC 8259 §6; RFC 7493 §2.2). Reading refuses a
--| fraction, a negative number and one over 2^53 − 1.
instance SafeNat.instJsonCodec: Json.Codec SafeNat := { described = Described.safeNat }

--| A `SafeInt` is a JSON number; see `SafeNat.instJsonCodec`.
instance SafeInt.instJsonCodec: Json.Codec SafeInt := { described = Described.safeInt }

--| A codec for a type whose values are text in a known form: `format` is
--| the form's name in JSON Schema (`date-time`), which an OpenAPI document
--| gives, and `expected` says what a text should have been when `read` finds
--| no value in it: `expected a day such as "2026-12-24", found "tomorrow"`.
--| `read (write x)` should be `Some x`; then `x` is read back from its JSON
--| ([`Json.decodeEncodeFormatted`]).
def Json.Codec.formatted (format expected: Text) (write: a → Text) (read: Text → Option a): Json.Codec a :=
  { described = Described.formatted format write (text => (read text).toResult (Json.notThat expected (JText text))) }

--| An `Instant` is its text in JSON, `"2026-12-24T14:08:01Z"`, which is RFC
--| 3339's: it says what it is, where a number wouldn't say seconds or
--| milliseconds. Reading takes what [`Instant.read`] does, an offset such as
--| `+01:00` too. The years 1 to 9999 are read back
--| ([`Json.decodeEncodeInstant`]); a moment outside them has no RFC 3339
--| text, and what is written for it is refused when read.
instance Instant.instJsonCodec: Json.Codec Instant :=
  Json.Codec.formatted "date-time" Json.momentForm Instant.text Instant.read

--| A `Date` is its text in JSON, `"2026-12-24"`. Reading takes what
--| [`Date.read`] does: the years 1 to 9999, which are read back
--| ([`Json.decodeEncodeDate`]).
instance Date.instJsonCodec: Json.Codec Date := Json.Codec.formatted "date" Json.dayForm Date.text Date.read

--| A list is a JSON array.
instance List.instJsonCodec [auto codec: Json.Codec a]: Json.Codec (List a) :=
  { described = Described.list codec.described }

--| An option is `null` or the value; as a record's field, a missing key,
--| `null` or the value, also where the value's codec is by hand. The top of this file says how an option of an option is told
--| apart.
instance Option.instJsonCodec [auto codec: Json.Codec a]: Json.Codec (Option a) :=
  { described = Described.option codec.described }

--| A type that can be an object's key: text, a number (written as its
--| digits), or a type that is one of those underneath. `toText` writes a key and `fromText` reads it back, or says
--| why it can't. An instance should read back every key it writes
--| ([`Json.FaithfulKey`]): then no two keys share a text, and a map is read
--| back from its JSON ([`Json.faithfulMap`]).
--|
--| `shape` is the form of the texts, which [`Json.outline`] and an OpenAPI
--| document say of a map's keys: `SWords` lists the words that `fromText`
--| reads, `SNat Quoted` is digits, and `SText` promises nothing. A program's
--| own key is a [`Spelling.jsonKey`], another key type underneath with that
--| one's shape by [`Json.Key.via`], or has any text by [`Json.Key.of`].
interface Json.Key (k: Type) = {
  toText: k → Text,
  fromText: Text → Result k Text,
  shape: Described.Shape
}

--| A key type from how a key is written and how it is read back, with
--| nothing said of which texts are keys.
def Json.Key.of (toText: k → Text) (fromText: Text → Result k Text): Json.Key k := { toText, fromText, shape = SText }

--| A key for `a` from one for `b`, as [`Json.Codec.via`] is of codecs: a
--| value is written as the key of `to` of it, and read by reading a `b` and
--| giving it to `from`, which may refuse. Where `from (to x)` is `Ok x`, every
--| key is read back if every `b` is ([`Json.faithfulKeyVia`]).
--|
--| The shape is the one of `b`'s keys, so a number wrapped in a type of the
--| program's own is still digits in an OpenAPI document. What `from` refuses
--| is not in the shape.
def Json.Key.via [auto inner: Json.Key b] (to: a → b) (from: b → Result a Text): Json.Key a := {
  toText = value => inner.toText (to value),
  fromText = text => (inner.fromText text).flatMap from,
  shape = inner.shape
}

instance Text.instJsonKey: Json.Key Text := { toText = text => text, fromText = text => Ok text, shape = SText }

--| Why a text isn't a number key.
def Json.Key.notNumber (kind text: Text): Text :=
  "the key \"${text.showingDirection}\" isn't ${kind} written the one way a key is: digits alone, with no zero in front, no plus sign and no spaces"

--| The number a key's text writes, if it writes it the one way
--| [`Nat.toText`] does: `"7"` is 7, and `"07"`, `"+7"` and `" 7"` are
--| refused, so that no two keys of an object are one number.
def Json.Key.readNat (text: Text): Result Nat Text :=
  text.toNat.flatMap (number => if number.toText == text then Some number else None)
    |> .toResult (Json.Key.notNumber "a whole number from 0 up" text)

--| The whole number a key's text writes, if it writes it the one way
--| [`Int.toText`] does: `"-7"` is -7, and `"-0"`, `"-07"` and `"+7"` are
--| refused.
def Json.Key.readInt (text: Text): Result Int Text :=
  text.toInt.flatMap (number => if number.toText == text then Some number else None)
    |> .toResult (Json.Key.notNumber "a whole number" text)

--| A `Nat` as an object's key is its digits: `{"7": …}`. A key is text in
--| JSON, so every reader keeps all of its digits, and a plain `Nat` of any
--| size is as exact here as a `SafeNat`. (As a value a plain `Nat` has no
--| JSON form of its own, [`Json.digits`]: that rule is about JSON numbers,
--| which some readers round.) Reading takes exactly what writing gives
--| ([`Json.Key.readNat`], [`Json.faithfulKeyNat`]).
--|
--| For a key type of a program's own that wraps a number, make its
--| instance from this one ([`Json.Key.via`]):
--|
--| ```stitchwort
--|   type ToolId = { value: Nat }
--|
--|   instance ToolId.jsonKey: Json.Key ToolId := Json.Key.via (.value) (value => Ok { value })
--| ```
instance Nat.instJsonKey: Json.Key Nat := { toText = Nat.toText, fromText = Json.Key.readNat, shape = SNat Quoted }

--| An `Int` as an object's key is its digits, with a minus sign below zero:
--| `{"-7": …}`; see [`Nat.instJsonKey`].
instance Int.instJsonKey: Json.Key Int := { toText = Int.toText, fromText = Json.Key.readInt, shape = SInt Quoted }

--| A `SafeNat` as an object's key is its digits; see [`Nat.instJsonKey`].
--| A key whose number is past a `SafeNat`'s bound is refused.
instance SafeNat.instJsonKey: Json.Key SafeNat := {
  toText = (.value.toText),
  fromText = text =>
    (Json.Key.readNat text).flatMap (number =>
      (SafeNat.ofNat number).toResult
        "the key \"${text.showingDirection}\" is past 9007199254740991, the most a SafeNat holds"),
  shape = SNat Quoted
}

--| A `SafeInt` as an object's key is its digits; see [`SafeNat.instJsonKey`].
instance SafeInt.instJsonKey: Json.Key SafeInt := {
  toText = (.value.toText),
  fromText = text =>
    (Json.Key.readInt text).flatMap (number =>
      (SafeInt.ofInt number).toResult
        "the key \"${text.showingDirection}\" is outside ±9007199254740991, the most a SafeInt holds"),
  shape = SInt Quoted
}

--| The word that data is, and `""` for data that isn't text.
def Described.Data.word: (data: Described.Data) → Text
  | DText word => word
  | _ => ""

--| The key of a type that is a word in JSON: each value is written as the
--| word that its codec gives, and read as the codec reads it. `@[json]` on a
--| type whose constructors have no fields makes the type a map's key by this,
--| so `Map Currency SafeNat` is an object such as `{"Gbp":1}`, its words
--| styled by `@[json.names "…"]` and given one by one by `@[json.name "…"]`.
--| An `instance` of [`Json.Key`] beside the type takes its place.
--|
--| Every key is read back if every value is ([`Json.faithfulKeyWords`]), and
--| any other key is refused with the words there are: `the key "Usd" isn't
--| "Gbp" or "Eur"`.
--|
--| A type with a constructor for unknown words (`@[json.other]`) has any
--| text for a key. Don't build that constructor with a known word in it: a
--| map that holds both has the same key twice in its JSON, and is refused
--| when read.
--|
--| Only for a codec that writes text: with any other, every key is `""`.
def Json.Key.ofWords (codec: Json.Codec a): Json.Key a := {
  toText = value => (codec.described.toData value).word,
  fromText = text =>
    (codec.described.fromData (DText text)).mapError (_ =>
      "the key \"${text.showingDirection}\" isn't ${Json.expects codec.described.shape}"),
  shape = codec.described.shape
}

--| A map is a JSON object, its entries in key order, where its keys can be
--| written as text ([`Json.Key`]: text, numbers as their digits, a type
--| marked `@[json]` that is a word, and one with a [`Spelling`] by
--| [`Spelling.jsonKey`]). A map
--| with other keys has no JSON form: use a list of entries.
instance Map.instJsonCodec [auto key: Json.Key k] [auto codec: Json.Codec v]: Json.Codec (Map k v [ord := o]) :=
  { described = Described.map codec.described key.shape key.toText key.fromText [ord := o] }

--| JSON is itself: a field of type `Json` holds free-form JSON.
instance Json.instJsonCodec: Json.Codec Json :=
  { described = { shape = SAny, toData = Json.toAny, fromData = data => Ok (Json.ofAny data) } }

--| A `Nat` of any size as a JSON number with all its digits. Not an
--| instance: `Nat` has no JSON form of its own, because a reader that keeps
--| numbers as 64-bit floats (JavaScript's `JSON.parse`) rounds a whole
--| number above 9007199254740991 with no error. A field that can stay
--| within that bound is a `SafeNat`; one that can't says which form it
--| takes, by passing this codec or [`Json.text`] where its type's is asked
--| for: `Json.shapeOf Nat [codec := Json.digits]`. Use this one between
--| programs that keep every digit.
def Json.digits: Json.Codec Nat := { described = Described.nat Digits }

--| A `Nat` of any size as its digits in quotes, `"9007199254740993"`,
--| which every reader keeps exactly; see [`Json.digits`].
def Json.text: Json.Codec Nat := { described = Described.nat Quoted }

--| An `Int` of any size as a JSON number with all its digits; see [`Json.digits`].
def Json.intDigits: Json.Codec Int := { described = Described.int Digits }

--| An `Int` of any size as its digits in quotes; see [`Json.digits`].
def Json.intText: Json.Codec Int := { described = Described.int Quoted }

--| A `SafeNat` as a number, which is read in quotes too: `3` or `"3"`. A
--| field marked `@[json.either]` is written and read so. The codecs beside
--| this one are for the other whole numbers.
def Json.eitherSafeNat: Json.Codec SafeNat := { described = { Described.safeNat | shape = SNat BoundedOrQuoted } }

--| A `SafeInt` as a number, read in quotes too; see [`Json.eitherSafeNat`].
def Json.eitherSafeInt: Json.Codec SafeInt := { described = { Described.safeInt | shape = SInt BoundedOrQuoted } }

--| A `Nat` of any size as its digits in quotes, read without them too.
def Json.eitherText: Json.Codec Nat := { described = Described.nat QuotedOrDigits }

--| A `Nat` of any size as a number, read in quotes too.
def Json.eitherDigits: Json.Codec Nat := { described = Described.nat DigitsOrQuoted }

--| An `Int` of any size as its digits in quotes, read without them too.
def Json.eitherIntText: Json.Codec Int := { described = Described.int QuotedOrDigits }

--| An `Int` of any size as a number, read in quotes too.
def Json.eitherIntDigits: Json.Codec Int := { described = Described.int DigitsOrQuoted }

--| A codec for a type whose values are a count of something, `unit`, which
--| a message says: `expected a whole number of seconds since 1970`. `format`
--| is JSON Schema's name for the form, if it has one. Any count is read
--| ([`Json.decodeEncodeCount`]).
def Json.Codec.count (unit: Text) (format: Option Text) (count: a → Int) (ofCount: Int → a): Json.Codec a := {
  described = {
    shape = SCount unit format,
    toData = value => DInt (count value),
    fromData = match
      | DInt number => Ok (ofCount number)
      | _ => Described.notA unit
  }
}

--| An `Instant` as the whole seconds since the start of 1970, `1680800504`,
--| at a field: `@[json.as Json.seconds] created: Instant`. What is written
--| leaves out the part of a second, so an instant on a whole second is read
--| back ([`Json.secondsReadBack`]), and any other as the last whole second
--| before it ([`Json.decodeEncodeSeconds`]).
def Json.seconds: Json.Codec Instant :=
  Json.Codec.count "seconds since 1970" (Some "unixtime") Instant.toSeconds Instant.ofSeconds

--| An `Instant` as the whole milliseconds since the start of 1970,
--| `1680800504000`, which is what JavaScript's `Date.now()` gives; see
--| [`Json.seconds`].
def Json.millis: Json.Codec Instant := Json.Codec.count "milliseconds since 1970" None Instant.toMillis Instant.ofMillis

--| The codec of a type that holds values of `a`, with `codec` for each of
--| them: `Json.Codec.within Json.seconds Json.Codec.described` describes a
--| `List Instant` as numbers. What `@[json.as …]` and `@[json.either]` on a
--| field are made with.
@[noReceiver]
def Json.Codec.within (codec: Json.Codec a) (field: [auto codec: Json.Codec a] → Described b): Described b :=
  field [codec := codec]
