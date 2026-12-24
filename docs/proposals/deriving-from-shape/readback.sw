-- The proof that a value is read back from its JSON, for each kind of marked
-- type, by hand in the one form a mark could write (SW-7806; §11 of
-- ../deriving-from-shape.md).

import Std (Bool, Decidable, Eq, Int, Json, List, Nat, Option, Result, SafeNat, Text, byDecision)

-- record, proof field
@[json]
type Weight = { grams: SafeNat, ok: 0 < grams.value ∧ grams.value ≤ 30000 }

theorem Weight.faithful: Json.IsFaithful Weight := {
  whole = byComputing,
  fits = (scope =>
    match | { grams, ok } => rewrite Json.faithfulSafeNat.fits (scope.inside (Json.shapeOf Weight)) grams),
  back = (match
    | { grams, ok } =>
      rewrite Json.faithfulSafeNat.back grams then
        Decidable.elimEq _ _ _ _ (_ => byComputing) (over => (over ok).impossible))
}

-- record: renamed, a held type, a default, an option
@[json]
type Parcel = {
  @[json.name "post_code"] postcode: Text,
  weight: Weight,
  fragile: Bool := False,
  note: Option Text
}

theorem Parcel.faithful: Json.IsFaithful Parcel :=
  let note := Json.faithfulOption Json.faithfulText
  {
    whole = byComputing,
    fits = (scope =>
      match
        | { postcode, weight, fragile, note = n } =>
          rewrite Json.faithfulText.fits (scope.inside (Json.shapeOf Parcel)) postcode,
              Weight.faithful.fits (scope.inside (Json.shapeOf Parcel)) weight,
              Json.faithfulBool.fits (scope.inside (Json.shapeOf Parcel)) fragile,
              note.fits (scope.inside (Json.shapeOf Parcel)) n),
    back = (match | { postcode, weight, fragile, note = n } => rewrite Weight.faithful.back weight, note.back n)
  }

-- list
@[json]
type Batch = { parcels: List Parcel }

theorem Batch.faithful: Json.IsFaithful Batch :=
  let h := Json.faithfulList Parcel.faithful
  {
    whole = byComputing,
    fits = (scope => match | { parcels } => rewrite h.fits (scope.inside (Json.shapeOf Batch)) parcels),
    back = (match | { parcels } => rewrite h.back parcels)
  }

-- union
@[json, json.tag "kind"]
type Event =
  | @[json.name "booked"] Booked (parcel: Parcel)
  | @[json.name "collected"] Collected (@[json.name "at"] depot: Text)
  | Lost

theorem Event.faithful: Json.IsFaithful Event := {
  whole = byComputing,
  fits = (scope =>
    match
      | Booked parcel => rewrite Parcel.faithful.fits (scope.inside (Json.shapeOf Event)) parcel
      | Collected depot => rewrite Json.faithfulText.fits (scope.inside (Json.shapeOf Event)) depot
      | Lost => byComputing),
  back = (match
    | Booked parcel => rewrite Parcel.faithful.back parcel
    | Collected depot => byComputing
    | Lost => byComputing)
}

-- numbers in text and digits
@[json]
type Ledger = {
  @[json.text] total: Nat,
  @[json.digits] entries: Nat,
  @[json.text] balance: Int
}

theorem Ledger.faithful: Json.IsFaithful Ledger := {
  whole = byComputing,
  fits = (scope =>
    match
      | { total, entries, balance } =>
        rewrite Json.faithfulQuoted.fits (scope.inside (Json.shapeOf Ledger)) total,
            Json.faithfulDigits.fits (scope.inside (Json.shapeOf Ledger)) entries,
            Json.faithfulIntQuoted.fits (scope.inside (Json.shapeOf Ledger)) balance),
  back = (match | { total, entries, balance } => byComputing)
}

-- enum
@[json]
type Colour = | Red | Green

theorem Colour.faithful: Json.IsFaithful Colour := {
  whole = byComputing,
  fits = (scope =>
    match
      | Red => byComputing
      | Green => byComputing),
  back = (match
    | Red => byComputing
    | Green => byComputing)
}

-- new type
@[json]
type ParcelId = new SafeNat

theorem ParcelId.faithful: Json.IsFaithful ParcelId := {
  whole = byComputing,
  fits = (scope => match | ParcelId value => rewrite Json.faithfulSafeNat.fits scope value),
  back = (match | ParcelId value => rewrite Json.faithfulSafeNat.back value)
}

-- parameter
@[json]
type Page (a: Type) = { items: List a, next: Option ParcelId }

theorem Page.faithful ∀ [a: Type] [auto codec: Json.Codec a] (item: Json.Faithful a codec): Json.IsFaithful (Page a) :=
  let items := Json.faithfulList item
  let next := Json.faithfulOption ParcelId.faithful
  {
    whole = byComputing,
    fits = (scope =>
      match
        | { items = i, next = n } =>
          rewrite items.fits (scope.inside (Json.shapeOf (Page a))) i,
              next.fits (scope.inside (Json.shapeOf (Page a))) n),
    back = (match | { items = i, next = n } => rewrite items.back i, next.back n)
  }

-- a bare parameter as a field
@[json]
type Box (value: Type) = { value: value, count: SafeNat }

theorem Box.faithful ∀ [value: Type] [auto codec: Json.Codec value]
    (item: Json.Faithful value codec):
    Json.IsFaithful (Box value) :=
  {
    whole = byComputing,
    fits = (scope =>
      match
        | { value = v, count } =>
          rewrite Json.resolveWhole (scope.inside (Json.shapeOf (Box value))) codec.described.shape item.whole,
              item.fits (scope.inside (Json.shapeOf (Box value))) v,
              Json.faithfulSafeNat.fits (scope.inside (Json.shapeOf (Box value))) count),
    back = (match | { value = v, count } => rewrite item.back v, Json.faithfulSafeNat.back count)
  }

-- defaults, an option of an option, free-form
@[json]
type Defaults = {
  note: Option Text := Some "none given",
  nested: Option (Option Text) := Some None,
  free: Option Json := Some Json.JNull,
  plain: Option Text
}

theorem Defaults.faithful: Json.IsFaithful Defaults :=
  let text := Json.faithfulOption Json.faithfulText
  let twice := Json.faithfulOption text
  let json := Json.faithfulOption Json.faithfulJson
  {
    whole = byComputing,
    fits = (scope =>
      match
        | { note, nested, free, plain } =>
          rewrite text.fits (scope.inside (Json.shapeOf Defaults)) note,
              twice.fits (scope.inside (Json.shapeOf Defaults)) nested,
              json.fits (scope.inside (Json.shapeOf Defaults)) free,
              text.fits (scope.inside (Json.shapeOf Defaults)) plain),
    back = (match
      | { note, nested, free, plain } => rewrite text.back note, twice.back nested, json.back free, text.back plain)
  }

-- a parameter that isn't a type
@[json]
type Bounded (max: Nat) = { value: SafeNat, ok: value.value ≤ max }

theorem Bounded.faithful ∀ [max: Nat]: Json.IsFaithful (Bounded max) := {
  whole = byComputing,
  fits = (scope =>
    match | { value, ok } => rewrite Json.faithfulSafeNat.fits (scope.inside (Json.shapeOf (Bounded max))) value),
  back = (match
    | { value, ok } =>
      rewrite Json.faithfulSafeNat.back value then
        Decidable.elimEq _ _ _ _ (_ => byComputing) (over => (over ok).impossible))
}
