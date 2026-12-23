-- Sample for json-numbers.md, option (e): the type decides. `Nat` has no
-- JSON conversion of its own; `SafeNat` is always a JSON number, and a `Nat`
-- field says `digits` or `text`. The instances are written as the mark would
-- generate them. parcel-refused.sw is the same with the choice left out.
namespace ParcelSafe

import Std (Fail, IO, List, Nat, SafeNat, Text)

type Json =
  | JNumber (number: Nat)
  | JText (text: Text)
  | JObject (fields: List (Text, Json))

def Json.render: Json → Text
  | JNumber n => "${n}"
  | JText t => "\"${t}\""
  | JObject fields => "{" ++ (Json.renderFields fields |> Text.join ',') ++ "}"

def Json.renderFields: List (Text, Json) → List Text
  | [] => []
  | [(name, value), ..rest] => ["\"${name}\":" ++ Json.render value, ..Json.renderFields rest]

interface Json.Codec (a: Type) = { encode: a → Json }

def Json.encode [auto codec: Json.Codec a] (x: a): Json := codec.encode x

instance textJson: Json.Codec Text := { encode = t => JText t }

-- Exact for every reader that keeps at least a 64-bit float.
instance safeNatJson: Json.Codec SafeNat := { encode = n => JNumber n.value }

-- No `instance: Json.Codec Nat`. The two ways to write one are ordinary
-- values, chosen by a field's attribute.
def Json.digits: Json.Codec Nat := { encode = n => JNumber n }

def Json.text: Json.Codec Nat := { encode = n => JText "${n}" }

-- @[json]
type Parcel = {
  id: SafeNat,
  grams: SafeNat,
  pence: SafeNat,
  -- @[json.text]
  trackingCode: Nat,
  -- @[json.digits]
  atoms: Nat
}

instance Parcel.jsonCodec: Json.Codec Parcel := {
  encode = p =>
    JObject [
      ("id", Json.encode p.id),
      ("grams", Json.encode p.grams),
      ("pence", Json.encode p.pence),
      ("trackingCode", Json.text.encode p.trackingCode),
      ("atoms", Json.digits.encode p.atoms)
    ]
}

-- How `SafeNat` reads in ordinary code.

-- A numeral is a `SafeNat` where one is expected.
def sample: Parcel :=
  { id = 41, grams = 1200, pence = 1250, trackingCode = 9007199254740993, atoms = 1180591620717411303424 }

-- Comparisons work, and the numeral beside one takes its type.
def Parcel.isHeavy (parcel: Parcel): Bool := parcel.grams > 20000

-- Arithmetic is on `.value` and gives a `Nat`, which has no largest value.
def totalPence (parcels: List Parcel): Nat := parcels.sumBy .pence.value

-- Going back needs the bound: a test at run time, here failing if it is broken.
def withSurcharge (parcel: Parcel): {Fail} Parcel :=
  let pence := (SafeNat.ofNat (parcel.pence.value + 250)).orFail "the price is too large to send"
  { parcel | pence = pence }

-- A proof about one is a proof about its `.value`; the bound is there to use.
theorem Parcel.gramsFit ∀ (parcel: Parcel): parcel.grams.value ≤ 9007199254740991 := parcel.grams.fits

test "numbers stay numbers, the two big ones as their author chose" :=
  Json.render (Json.encode sample)
    == "{\"id\":41,\"grams\":1200,\"pence\":1250,\"trackingCode\":\"9007199254740993\",\"atoms\":1180591620717411303424}"

test "heavy" := !sample.isHeavy

test "total" := totalPence [sample, sample] == 2500

def main(): {IO} () := IO.print (Json.render (Json.encode sample))

-- A domain type that already proves a bound converts with no test and no
-- failure: its own proof gives the one `SafeNat` asks for.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

def Weight.toSafe (weight: Weight): SafeNat :=
  { value = weight.grams, fits = Nat.leTrans weight.grams 30000 9007199254740991 weight.ok.right byComputing }
