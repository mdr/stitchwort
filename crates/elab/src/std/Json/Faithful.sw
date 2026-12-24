import Described.Data (DCase, DText)
import Described.Shape (SOption, SRef)

-- `Json.Faithful`: a codec all of whose values are read back from their
-- JSON, stated so that a type's proof is made of its fields' proofs. The
-- library's codecs are faithful, and a list, an option or a map of a
-- faithful codec is; a map also needs its keys read back from their text
-- (`Json.FaithfulKey`).

--| Whether the shape is a reference to an enclosing shape.
def Json.isRef: (shape: Described.Shape) → Bool := matches | SRef _

--| A codec that reads back every value it writes
--| ([`Json.Faithful.decodeEncode`]). `fits` holds inside any shapes, so
--| that the codec's values fit as the fields of another type and inside
--| themselves; `whole` says the type's own shape is no bare reference,
--| which means the same shape wherever it stands.
type Json.Faithful (a: Type) (codec: Json.Codec a): Prop = {
  whole: Json.isRef codec.described.shape = False,
  fits: ∀ (scope: Described.Scope) (x: a) => Json.fits scope codec.described.shape (codec.described.toData x),
  back: ∀ (x: a) => codec.described.fromData (codec.described.toData x) = Ok x
}

--| Decoding what a faithful codec encoded gives the value back. About JSON
--| values, not their text.
theorem Json.Faithful.decodeEncode ∀ [a: Type] [auto codec: Json.Codec a]
    (faithful: Json.Faithful a codec) (x: a):
    Json.decode (Json.encode x) = Ok x :=
  Json.decodeEncode x (faithful.fits Described.Scope.empty x) (faithful.back x)

--| A shape that is no reference stands for itself in any scope.
theorem Json.resolveWhole ∀ (scope: Described.Scope) (shape: Described.Shape)
    (whole: Json.isRef shape = False):
    scope.resolve shape = shape :=
  match shape with
    | SRef _ => cases
    | other => byComputing

--| Text is read back.
theorem Json.faithfulText: Json.Faithful Text Text.instJsonCodec :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| A boolean is read back.
theorem Json.faithfulBool: Json.Faithful Bool Bool.instJsonCodec :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| A `SafeNat` is read back: its type keeps it within the bound a JSON
--| number is read under.
theorem Json.faithfulSafeNat: Json.Faithful SafeNat SafeNat.instJsonCodec :=
  { whole = byComputing, fits = (scope x => x.fits), back = (x => rewrite SafeNat.ofNatOfValue x) }

--| A `SafeInt` is read back, as a `SafeNat` is.
theorem Json.faithfulSafeInt: Json.Faithful SafeInt SafeInt.instJsonCodec :=
  { whole = byComputing, fits = (scope x => x.fits), back = (x => rewrite SafeInt.ofIntOfValue x) }

--| A `Nat` of any size, written as a number in digits, is read back.
theorem Json.faithfulDigits: Json.Faithful Nat Json.digits :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| A `Nat` of any size, written in quotes, is read back.
theorem Json.faithfulQuoted: Json.Faithful Nat Json.text :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| An `Int` of any size, written as a number in digits, is read back.
theorem Json.faithfulIntDigits: Json.Faithful Int Json.intDigits :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| An `Int` of any size, written in quotes, is read back.
theorem Json.faithfulIntQuoted: Json.Faithful Int Json.intText :=
  { whole = byComputing, fits = (scope x => byComputing), back = (x => byComputing) }

--| The data of a list's items fits the items' shape.
theorem Json.fitsItemsMap ∀ (scope: Described.Scope) (shape: Described.Shape) (toData: a → Described.Data)
    (xs: List a) (fits: ∀ (x: a) => Json.fits scope shape (toData x)):
    Json.fitsItems scope shape (xs.map toData) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite fits x then Json.fitsItemsMap scope shape toData rest fits

--| A list's items are read back from their data, from any place on.
theorem Described.readItemsMap ∀ (toData: a → Described.Data) (fromData: Described.Data → Result a Described.Refusal)
    (index: Nat) (xs: List a)
    (back: ∀ (x: a) => fromData (toData x) = Ok x):
    Described.readItems fromData index (xs.map toData) = Ok xs :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite back x, Described.readItemsMap toData fromData (index + 1) rest back

--| A list of a faithful codec's values is read back.
theorem Json.faithfulList ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.Faithful a codec):
    Json.Faithful (List a) List.instJsonCodec :=
  {
    whole = byComputing,
    fits = (scope xs =>
      rewrite Json.resolveWhole scope codec.described.shape item.whole then
        Json.fitsItemsMap scope codec.described.shape codec.described.toData xs (item.fits scope)),
    back = (xs => Described.readItemsMap codec.described.toData codec.described.fromData 0 xs item.back)
  }

--| A value that fits a shape which is no reference fits as an option's value.
theorem Json.fitsSome ∀ (scope: Described.Scope) (shape: Described.Shape) (data: Described.Data)
    (whole: Json.isRef shape = False) (fits: Json.fits scope shape data):
    Json.fits scope (SOption shape) (DCase 1 [data]) :=
  match shape with
    | SRef _ => cases
    | other => fits

--| An option of a faithful codec's values is read back.
theorem Json.faithfulOption ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.Faithful a codec):
    Json.Faithful (Option a) Option.instJsonCodec :=
  {
    whole = byComputing,
    fits = (scope option =>
      match option with
        | None => byComputing
        | Some x =>
          Json.fitsSome scope codec.described.shape (codec.described.toData x) item.whole (item.fits scope x)),
    back = (match
      | None => byComputing
      | Some x => rewrite item.back x)
  }

--| Free-form JSON is the JSON its data was made from.
theorem Json.ofAnyToAny ∀ (json: Json): Json.ofAny (Json.toAny json) = json := match json with
  | JNull | JBool _ | JText _ => byComputing
  | JNumber { digits, exponent } => byComputing
  | JList items => rewrite Json.ofAnyItemsToAny items
  | JObject fields => rewrite Json.ofAnyFieldsToAny fields

--| [`Json.ofAnyToAny`] for an array's items.
theorem Json.ofAnyItemsToAny ∀ (items: List Json): Json.ofAnyItems (Json.toAnyItems items) = items := match items with
  | [] => byComputing
  | [item, ..rest] => rewrite Json.ofAnyToAny item, Json.ofAnyItemsToAny rest

--| [`Json.ofAnyToAny`] for an object's entries, keys repeated or not.
theorem Json.ofAnyFieldsToAny ∀ (fields: List (Text, Json)): Json.ofAnyFields (Json.toAnyFields fields) = fields :=
  match fields with
    | [] => byComputing
    | [(key, value), ..rest] => rewrite Json.ofAnyToAny value, Json.ofAnyFieldsToAny rest

--| Free-form JSON is read back.
theorem Json.faithfulJson: Json.Faithful Json Json.instJsonCodec := {
  whole = byComputing,
  fits = (scope json => rewrite Json.ofAnyToAny json, DecEq.refl (Json.toAny json)),
  back = (json => rewrite Json.ofAnyToAny json)
}

--| A key type whose every key is read back from the text it is written as
--| ([`Json.Key`]'s `toText`, then `fromText`). So two different keys are
--| never written as the same text ([`Json.FaithfulKey.textsApart`]), and
--| a map's object has each of its keys once.
type Json.FaithfulKey (k: Type) (key: Json.Key k): Prop = {
  back: ∀ (x: k) => key.fromText (key.toText x) = Ok x
}

--| Keys written as the same text are the same key.
theorem Json.FaithfulKey.textsApart ∀ [k: Type] [auto key: Json.Key k]
    (faithful: Json.FaithfulKey k key) (x y: k)
    (same: key.toText x = key.toText y):
    x = y :=
  Result.okInjective
    (calc Ok x
      _ = key.fromText (key.toText x) := (faithful.back x).flipped
      _ = key.fromText (key.toText y) := Eq.cong key.fromText same
      _ = Ok y := faithful.back y)

--| A text key is read back: it is its own text.
theorem Json.faithfulKeyText: Json.FaithfulKey Text Text.instJsonKey := { back = (x => byComputing) }

--| The data of a map's entries fits the values' shape. `entryData` is the
--| data of one entry, which `isEntry` says is its key's text and its
--| value's data.
theorem Json.fitsEntriesMap ∀ (scope: Described.Scope) (shape: Described.Shape) (keyText: k → Text)
    (toData: v → Described.Data) (entryData: (k, v) → Described.Data)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), toData value])
    (entries: List (k, v)) (fits: ∀ (x: v) => Json.fits scope shape (toData x)):
    Json.fitsEntries scope shape (entries.map entryData) :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      rewrite isEntry key value, fits value then
        Json.fitsEntriesMap scope shape keyText toData entryData isEntry rest fits

--| A map's entries are read back from their data: each key from its text,
--| each value from its data.
theorem Described.readEntriesMap ∀ (item: Described v) (keyText: k → Text)
    (keyOf: Text → Result k Text) (entryData: (k, v) → Described.Data)
    (isEntry: ∀ (key: k) (value: v) => entryData (key, value) = DCase 0 [DText (keyText key), item.toData value])
    (entries: List (k, v))
    (keyBack: ∀ (key: k) => keyOf (keyText key) = Ok key)
    (back: ∀ (x: v) => item.fromData (item.toData x) = Ok x):
    Result.traverse (entries.map entryData) (Described.entry item keyOf) = Ok entries :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] =>
      rewrite Result.traverseCons (Described.entry item keyOf) (entryData (key, value)) (rest.map entryData),
          isEntry key value,
          keyBack key,
          back value,
          Described.readEntriesMap item keyText keyOf entryData isEntry rest keyBack back

--| A map is read back when its keys are read back from their text and its
--| values from their JSON.
-- Its data is its entries in key order; they are read back as the same
-- list (`Described.readEntriesMap`), and a map is the map of its own
-- entries (`Map.fromListToList`).
theorem Json.faithfulMap ∀ [k v: Type] [auto ord: Ord k] [auto key: Json.Key k] [auto codec: Json.Codec v]
    (keys: Json.FaithfulKey k key)
    (item: Json.Faithful v codec):
    Json.Faithful (Map k v) Map.instJsonCodec :=
  {
    whole = byComputing,
    fits = (scope map =>
      rewrite Json.resolveWhole scope codec.described.shape item.whole then
        Json.fitsEntriesMap scope codec.described.shape key.toText codec.described.toData
          ((entryKey, value) => DCase 0 [DText (key.toText entryKey), codec.described.toData value])
          (entryKey value => byComputing)
          (Map.toList map)
          (item.fits scope)),
    back = (map =>
      rewrite Described.readEntriesMap codec.described key.toText key.fromText
            ((entryKey, value) => DCase 0 [DText (key.toText entryKey), codec.described.toData value])
            (entryKey value => byComputing)
            (Map.toList map)
            keys.back
            item.back,
          Map.fromListToList map)
  }

--| A map from text to booleans is read back from its JSON value.
theorem Json.faithfulMapExample ∀ (map: Map Text Bool): Json.decode (Json.encode map) = Ok map :=
  Json.Faithful.decodeEncode (Json.faithfulMap Json.faithfulKeyText Json.faithfulBool) map

test "Json.Faithful: a map's JSON, and its text, are read back" :=
  let map: Map Text (List Bool) := [("b", [True]), ("a", []), ("", [False, True])].toMap
  Json.decode (Json.encode map) == Ok map ∧ Json.decodeText (Json.encodeText map) == Ok map
