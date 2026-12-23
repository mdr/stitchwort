-- Experiment for deriving-from-shape.md, options (a) and (b): a type's shape
-- as an ordinary value (`Code`), one generic JSON encoder and decoder over
-- it, and hand-written descriptions of the kind a compiler would derive.
namespace Shapes

import Std (DecEq, Decidable, Empty, Either, IO, List, Nat, Option, Text)

type Json =
  | JNull
  | JBool (bool: Bool)
  | JNumber (number: Nat)
  | JText (text: Text)
  | JList (items: List Json)
  | JObject (fields: List (Text, Json))

-- The universe: codes for values, for a record's fields, for a union's cases

type Code =
  | CNat
  | CText
  | CBool
  | CList (item: Code)
  | CRecord (fields: Fields)
  | CUnion (alts: Cases)

type Fields = | FNil | FCons (name: Text) (code: Code) (rest: Fields)

type Cases = | KNil | KCons (tag: Text) (fields: Fields) (rest: Cases)

def Code.Value: Code → Type
  | CNat => Nat
  | CText => Text
  | CBool => Bool
  | CList item => List (Code.Value item)
  | CRecord fields => Fields.Value fields
  | CUnion alts => Cases.Value alts

def Fields.Value: Fields → Type
  | FNil => ()
  | FCons _ code rest => (Code.Value code, Fields.Value rest)

def Cases.Value: Cases → Type
  | KNil => Empty
  | KCons _ fields rest => Either (Fields.Value fields) (Cases.Value rest)

--| The value of the first field called `name`.
def Json.find (name: Text): List (Text, Json) → Option Json
  | [] => None
  | [(key, value), ..rest] => if key = name then Some value else Json.find name rest

-- One encoder for every described type

def Code.encode: (code: Code) → Code.Value code → Json
  | CNat, n => JNumber n
  | CText, t => JText t
  | CBool, b => JBool b
  | CList item, xs => JList (Code.encodeAll item xs)
  | CRecord fields, r => JObject (Fields.encode fields r)
  | CUnion alts, u => JObject (Cases.encode alts u)

def Code.encodeAll: (code: Code) → List (Code.Value code) → List Json
  | _, [] => []
  | code, [x, ..rest] => [Code.encode code x, ..Code.encodeAll code rest]

def Fields.encode: (fields: Fields) → Fields.Value fields → List (Text, Json)
  | FNil, _ => []
  | FCons name code rest, r => [(name, Code.encode code r.fst), ..Fields.encode rest r.snd]

def Cases.encode: (alts: Cases) → Cases.Value alts → List (Text, Json)
  | KNil, never => Empty.absurd never
  | KCons tag fields rest, Left r => [("tag", JText tag), ..Fields.encode fields r]
  | KCons tag fields rest, Right other => Cases.encode rest other

-- One decoder, whose errors say where in the document they are

def Code.decode: (code: Code) → (path: Text) → Json → Result (Code.Value code) Text
  | CNat, _, JNumber n => Ok n
  | CNat, path, _ => Err "${path}: expected a number"
  | CText, _, JText t => Ok t
  | CText, path, _ => Err "${path}: expected text"
  | CBool, _, JBool b => Ok b
  | CBool, path, _ => Err "${path}: expected true or false"
  | CList item, path, JList items => Code.decodeAll item path 0 items
  | CList item, path, _ => Err "${path}: expected a list"
  | CRecord fields, path, JObject entries => Fields.decode fields path entries
  | CRecord fields, path, _ => Err "${path}: expected an object"
  | CUnion alts, path, JObject entries =>
    match Json.find "tag" entries with
      | Some (JText tag) => Cases.decode alts path tag entries
      | _ => Err "${path}.tag: expected a tag"
  | CUnion alts, path, _ => Err "${path}: expected an object"

def Code.decodeAll: (code: Code) → (path: Text) → (index: Nat) → List Json → Result (List (Code.Value code)) Text
  | _, _, _, [] => Ok []
  | code, path, index, [item, ..rest] =>
    match Code.decode code "${path}[${index}]" item with
      | Err why => Err why
      | Ok x =>
        match Code.decodeAll code path (index + 1) rest with
          | Err why => Err why
          | Ok xs => Ok [x, ..xs]

def Fields.decode: (fields: Fields) → (path: Text) → List (Text, Json) → Result (Fields.Value fields) Text
  | FNil, _, _ => Ok ()
  | FCons name code rest, path, entries =>
    match Json.find name entries with
      | None => Err "${path}: missing field '${name}'"
      | Some json =>
        match Code.decode code "${path}.${name}" json with
          | Err why => Err why
          | Ok x =>
            match Fields.decode rest path entries with
              | Err why => Err why
              | Ok r => Ok (x, r)

def Cases.decode: (alts: Cases) → (path: Text) → (tag: Text) → List (Text, Json) → Result (Cases.Value alts) Text
  | KNil, path, tag, _ => Err "${path}.tag: no case '${tag}'"
  | KCons name fields rest, path, tag, entries =>
    if name = tag then
      match Fields.decode fields path entries with
        | Err why => Err why
        | Ok r => Ok (Left r)
    else
      match Cases.decode rest path tag entries with
        | Err why => Err why
        | Ok other => Ok (Right other)

-- What a compiler would derive for each type: its code, the way there, and
-- the way back, which may refuse (a refined type's proof is checked here)

interface Shaped (a: Type) = {
  code: Code,
  toValue: a → Code.Value code,
  fromValue: Code.Value code → Result a Text,
  thereAndBack: ∀ (x: a) => fromValue (toValue x) = Ok x
}

def toJson [auto shaped: Shaped a] (x: a): Json := Code.encode shaped.code (shaped.toValue x)

def fromJson [auto shaped: Shaped a] (json: Json): Result a Text := match Code.decode shaped.code "$" json with
  | Err why => Err why
  | Ok value => shaped.fromValue value

instance natShaped: Shaped Nat :=
  { code = CNat, toValue = n => n, fromValue = n => Ok n, thereAndBack = n => byComputing }

instance textShaped: Shaped Text :=
  { code = CText, toValue = t => t, fromValue = t => Ok t, thereAndBack = t => byComputing }

-- Hand-written, as derived: a record

type Booking = { postcode: Text, grams: Nat }

instance Booking.shaped: Shaped Booking := {
  code = CRecord (FCons "postcode" CText (FCons "grams" CNat FNil)),
  toValue = b => (b.postcode, (b.grams, ())),
  fromValue = v => Ok { postcode = v.fst, grams = v.snd.fst },
  thereAndBack = b => byComputing
}

test "a record, out and back" :=
  fromJson (toJson ({ postcode = "EH1 1AA", grams = 1200 }: Booking))
    == Ok ({ postcode = "EH1 1AA", grams = 1200 }: Booking)

test "a wrong value says where" :=
  (fromJson (JObject [("postcode", JText "EH1"), ("grams", JText "heavy")]): Result Booking Text)
    == Err "$.grams: expected a number"

-- A refined type: the proof is not in the JSON, so the way back checks it

type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.parse (grams: Nat): Result Weight Text :=
  if h: 0 < grams ∧ grams ≤ 30000 then Ok { grams, ok = h }
  else Err "a parcel weighs between 1 g and 30 kg, not ${grams} g"

theorem Weight.parseOwn ∀ (weight: Weight): Weight.parse weight.grams = Ok weight :=
  Decidable.elimEq _ _ _ (Ok weight) (h => byComputing) (r => (r weight.ok).impossible)

instance Weight.shaped: Shaped Weight :=
  { code = CNat, toValue = w => w.grams, fromValue = Weight.parse, thereAndBack = Weight.parseOwn }

test "a refined field is checked on the way in" :=
  ((fromJson (JNumber 5000000): Result Weight Text) |> .map .grams)
    == Err "a parcel weighs between 1 g and 30 kg, not 5000000 g"

-- A new type, and a union: one object per case, with its name under "tag"

type ParcelId = new Nat

instance ParcelId.shaped: Shaped ParcelId :=
  { code = CNat, toValue = id => id.value, fromValue = n => Ok (ParcelId n), thereAndBack = id => byComputing }

type ParcelError =
  | WeightRefused (grams: Nat)
  | CourierRefused (why: Text)
  | NoSuchParcel (id: ParcelId)

instance ParcelError.shaped: Shaped ParcelError := {
  code = CUnion
    (KCons "WeightRefused"
      (FCons "grams" CNat FNil)
      (KCons "CourierRefused" (FCons "why" CText FNil) (KCons "NoSuchParcel" (FCons "id" CNat FNil) KNil))),
  toValue = match
    | WeightRefused grams => Left (grams, ())
    | CourierRefused why => Right (Left (why, ()))
    | NoSuchParcel id => Right (Right (Left (id.value, ()))),
  fromValue = match
    | Left (grams, _) => Ok (WeightRefused grams)
    | Right (Left (why, _)) => Ok (CourierRefused why)
    | Right (Right (Left (id, _))) => Ok (NoSuchParcel (ParcelId id))
    | Right (Right (Right never)) => Empty.absurd never,
  thereAndBack = match
    | WeightRefused grams => byComputing
    | CourierRefused why => byComputing
    | NoSuchParcel id => byComputing
}

test "a union, out and back" := fromJson (toJson (NoSuchParcel (ParcelId 7))) == Ok (NoSuchParcel (ParcelId 7))

test "an unknown case says so" :=
  (fromJson (JObject [("tag", JText "Lost")]): Result ParcelError Text) == Err "$.tag: no case 'Lost'"

-- A type with a parameter: its description is a function of the parameter's

type Page (a: Type) = { items: List a, next: Nat }

def allFrom [auto shaped: Shaped a]: List (Code.Value shaped.code) → Result (List a) Text
  | [] => Ok []
  | [value, ..rest] =>
    match shaped.fromValue value with
      | Err why => Err why
      | Ok x =>
        match allFrom rest with
          | Err why => Err why
          | Ok xs => Ok [x, ..xs]

theorem allFromOwn ∀ [auto shaped: Shaped a] (xs: List a): allFrom (xs.map shaped.toValue) = Ok xs := match xs with
  | [] => byComputing
  | [x, ..rest] => rewrite shaped.thereAndBack x, allFromOwn rest

instance Page.shaped [auto shaped: Shaped a]: Shaped (Page a) := {
  code = CRecord (FCons "items" (CList shaped.code) (FCons "next" CNat FNil)),
  toValue = page => (page.items.map shaped.toValue, (page.next, ())),
  fromValue = value =>
    match allFrom value.fst with
      | Err why => Err why
      | Ok items => Ok { items, next = value.snd.fst },
  thereAndBack = page => rewrite allFromOwn page.items
}

test "a page of bookings" :=
  toJson ({ items = [{ postcode = "EH1", grams = 5 }], next = 2 }: Page Booking)
    == JObject [("items", JList [JObject [("postcode", JText "EH1"), ("grams", JNumber 5)]]), ("next", JNumber 2)]

-- The round trip. A code is faithful when decoding undoes encoding; a
-- described type whose code is faithful then round-trips through JSON.

def Code.Faithful (code: Code): Prop :=
  ∀ (path: Text) (value: Code.Value code) => Code.decode code path (Code.encode code value) = Ok value

theorem roundTrip ∀ [auto shaped: Shaped a] (faithful: Code.Faithful shaped.code) (x: a): fromJson (toJson x) = Ok x :=
  rewrite faithful "$" (shaped.toValue x), shaped.thereAndBack x

theorem Code.faithfulNat: Code.Faithful CNat := path value => byComputing

theorem Code.faithfulText: Code.Faithful CText := path value => byComputing

theorem Code.decodeAllOwn ∀ (item: Code)
    (faithful: Code.Faithful item)
    (path: Text) (index: Nat)
    (values: List (Code.Value item)):
    Code.decodeAll item path index (Code.encodeAll item values) = Ok values :=
  match values with
    | [] => byComputing
    | [value, ..rest] =>
      rewrite faithful "${path}[${index}]" value, Code.decodeAllOwn item faithful path (index + 1) rest

theorem Code.faithfulList ∀ (item: Code) (faithful: Code.Faithful item): Code.Faithful (CList item) := path values =>
  Code.decodeAllOwn item faithful path 0 values

-- Records, once for all of them. Fields are found by name, so the names
-- must differ: `Fields.Sound` says so, and for a given record it computes.

theorem Json.findHere ∀ (name: Text) (value: Json) (rest: List (Text, Json)):
    Json.find name [(name, value), ..rest] = Some value :=
  DecEq.reflDecide name (Some value) (Json.find name rest)

theorem Json.findSkip ∀ (name: Text) (front back: List (Text, Json))
    (absent: Json.find name front = None):
    Json.find name (front ++ back) = Json.find name back :=
  match front, absent with
    | [], _ => byComputing
    | [(key, value), ..rest], absent =>
      match DecEq.split key name with
        | Inl same => (rewrite same, Json.findHere name value rest at absent then cases)
        | Inr differ =>
          rewrite DecEq.ifNe differ then Json.findSkip name rest back (rewrite DecEq.ifNe differ at absent then absent)

--| None of the fields' names is among `front`'s.
def Fields.Apart: Fields → List (Text, Json) → Prop
  | FNil, _ => True = True
  | FCons name _ rest, front => Json.find name front = None ∧ Fields.Apart rest front

--| Every field's code is faithful, and no two fields share a name.
def Fields.Sound: Fields → Prop
  | FNil => True = True
  | FCons name code rest =>
    Code.Faithful code ∧ Fields.Sound rest ∧ (∀ (json: Json) => Fields.Apart rest [(name, json)])

theorem Fields.apartNil ∀ (fields: Fields): Fields.Apart fields [] := match fields with
  | FNil => byComputing
  | FCons name code rest => Both byComputing (Fields.apartNil rest)

theorem Fields.apartAppend ∀ (fields: Fields) (front: List (Text, Json)) (name: Text) (json: Json)
    (before: Fields.Apart fields front)
    (here: Fields.Apart fields [(name, json)]):
    Fields.Apart fields (front ++ [(name, json)]) :=
  match fields, before, here with
    | FNil, _, _ => byComputing
    | FCons other code rest, before, here =>
      Both
        (rewrite Json.findSkip other front [(name, json)] before.left then here.left)
        (Fields.apartAppend rest front name json before.right here.right)

theorem Fields.decodeOwn ∀ (fields: Fields)
    (sound: Fields.Sound fields)
    (path: Text) (front: List (Text, Json))
    (apart: Fields.Apart fields front)
    (record: Fields.Value fields):
    Fields.decode fields path (front ++ Fields.encode fields record) = Ok record :=
  match fields, sound, apart, record with
    | FNil, _, _, () => byComputing
    | FCons name code rest, sound, apart, (x, others) =>
      let entry := (name, Code.encode code x)
      let regroup: front ++ [entry, ..Fields.encode rest others] = (front ++ [entry]) ++ Fields.encode rest others :=
        (List.appendAssoc front [entry] (Fields.encode rest others)).flipped
      rewrite Json.findSkip name front [entry, ..Fields.encode rest others] apart.left,
          Json.findHere name (Code.encode code x) (Fields.encode rest others),
          sound.left "${path}.${name}" x,
          regroup,
          Fields.decodeOwn rest sound.right.left path
            (front ++ [entry])
            (Fields.apartAppend rest front name
              (Code.encode code x)
              apart.right
              (sound.right.right (Code.encode code x)))
            others

theorem Code.faithfulRecord ∀ (fields: Fields) (sound: Fields.Sound fields): Code.Faithful (CRecord fields) :=
  path record => Fields.decodeOwn fields sound path [] (Fields.apartNil fields) record

-- Unions, once for all of them: the tags must differ, and no field may be
-- called "tag".

--| The tag a value of a union is written with.
def Cases.tagOf: (alts: Cases) → Cases.Value alts → Text
  | KNil, never => Empty.absurd never
  | KCons tag _ _, Left _ => tag
  | KCons _ _ rest, Right other => Cases.tagOf rest other

def Cases.Sound: Cases → Prop
  | KNil => True = True
  | KCons name fields rest =>
    Fields.Sound fields
      ∧ (∀ (json: Json) => Fields.Apart fields [("tag", json)])
      ∧ (∀ (other: Cases.Value rest) => name ≠ Cases.tagOf rest other)
      ∧ Cases.Sound rest

theorem Cases.findTag ∀ (alts: Cases)
    (value: Cases.Value alts):
    Json.find "tag" (Cases.encode alts value) = Some (JText (Cases.tagOf alts value)) :=
  match alts, value with
    | KNil, never => never.impossible
    | KCons tag fields rest, Left record => byComputing
    | KCons tag fields rest, Right other => Cases.findTag rest other

theorem Cases.decodeOwn ∀ (alts: Cases)
    (sound: Cases.Sound alts) (path: Text)
    (value: Cases.Value alts):
    Cases.decode alts path (Cases.tagOf alts value) (Cases.encode alts value) = Ok value :=
  match alts, sound, value with
    | KNil, _, never => never.impossible
    | KCons tag fields rest, sound, Left record =>
      rewrite DecEq.reflDecide tag _ _,
          Fields.decodeOwn fields sound.left path [("tag", JText tag)] (sound.right.left (JText tag)) record
    | KCons tag fields rest, sound, Right other =>
      rewrite DecEq.ifNe (sound.right.right.left other) _ _, Cases.decodeOwn rest sound.right.right.right path other

theorem Code.faithfulUnion ∀ (alts: Cases) (sound: Cases.Sound alts): Code.Faithful (CUnion alts) := path value =>
  rewrite Cases.findTag alts value, Cases.decodeOwn alts sound path value

-- For one type the conditions are computations: its names are literals.

theorem Booking.faithful: Code.Faithful Booking.shaped.code :=
  Code.faithfulRecord _
    (Both Code.faithfulText
      (Both (Both Code.faithfulNat (Both byComputing (json => byComputing))) (json => Both byComputing byComputing)))

theorem Booking.roundTrip ∀ (booking: Booking): fromJson (toJson booking) = Ok booking :=
  roundTrip Booking.faithful booking

theorem Weight.roundTrip ∀ (weight: Weight): fromJson (toJson weight) = Ok weight := roundTrip Code.faithfulNat weight

theorem Page.faithful ∀ [a: Type] [auto shaped: Shaped a]
    (faithful: Code.Faithful shaped.code):
    Code.Faithful (Shaped.code [shaped := Page.shaped [a := a]]) :=
  path value =>
    match value with | (items, (next, ())) => rewrite Code.decodeAllOwn shaped.code faithful "${path}.items" 0 items

theorem Page.roundTrip ∀ (page: Page Booking): fromJson (toJson page) = Ok page :=
  roundTrip (Page.faithful Booking.faithful) page

def main(): {IO} () :=
  IO.print "${(fromJson (JObject [("postcode", JText "EH1")]): Result Booking Text)}"
  IO.print
    "${(fromJson (JObject [("items", JList [JObject [("postcode", JText "EH1"), ("grams", JBool True)]]), ("next", JNumber 2)]): Result (Page Booking) Text)}"
