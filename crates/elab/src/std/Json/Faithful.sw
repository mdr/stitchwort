import Described.Data (DCase)
import Described.Shape (SOption, SRef)

-- `Json.Faithful`: a codec all of whose values are read back from their
-- JSON, stated so that a type's proof is made of its fields' proofs. The
-- library's codecs are faithful (all but `Map`'s, which is not proved yet),
-- and a list or an option of a faithful codec is.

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
