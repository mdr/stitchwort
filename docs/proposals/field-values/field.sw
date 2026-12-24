import Std (Described, IO, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Described.Shape (SRecord, SOption)
import Std.Described.Data (DCase)

@[json]
type Weight = { grams: SafeNat }

@[json]
type Parcel = {
  owner: Text,
  sender: Text,
  @[json.name "weight_g"] weight: Weight,
  note: Option Text
}

--| The place of the field written `name` among a record's fields, if its shape is `wanted`.
def placeOf (name: Text) (wanted: Described.Shape) (place: Nat): (fields: List Described.Field) → Option Nat
  | [] => None
  | [field, ..rest] =>
    if field.name == name then (if field.shape == wanted then Some place else None)
    else placeOf name wanted (place + 1) rest

def fieldPlace (shape: Described.Shape) (name: Text) (wanted: Described.Shape): Option Nat := match shape with
  | SRecord _ fields => placeOf name wanted 0 fields
  | _ => None

--| A field of `r` holding an `a`: the names on the way to it, as the format writes them, and the way to its data.
type Field (r: Type) (a: Type) = {
  path: List Text,
  data: Described.Data → Option Described.Data
}

--| The field of `r` written `name`, which holds an `a`: refused when compiled if `r` has no such field or it holds another type.
def Field.of (r a: Type) [auto whole: Json.Codec r] [auto part: Json.Codec a] (name: Text)
    [auto found: (fieldPlace (Json.shapeOf r) name (Json.shapeOf a)).isSome = True]:
    Field r a :=
  {
    path = [name],
    data = whole =>
      match (whole, fieldPlace (Json.shapeOf r) name (Json.shapeOf a)) with
        | (DCase 0 values, Some place) => List.get values place
        | _ => None
  }

--| A field of a field.
def Field.then (outer: Field r a) (inner: Field a b): Field r b :=
  { path = outer.path ++ inner.path, data = whole => (outer.data whole).flatMap inner.data }

def Field.at (field: Field r a): Text := Text.joinWith field.path "."

--| The field's value in `record`.
def Field.get [auto whole: Json.Codec r] [auto part: Json.Codec a] (field: Field r a) (record: r): Option a :=
  (field.data (Json.dataOf record)).flatMap (data => (Json.valueOf data).toOption)

def Parcel.owner': Field Parcel Text := Field.of Parcel Text "owner"
def Parcel.weight': Field Parcel Weight := Field.of Parcel Weight "weight_g"
def Parcel.note': Field Parcel (Option Text) := Field.of Parcel (Option Text) "note"
def Parcel.grams': Field Parcel SafeNat := Parcel.weight'.then (Field.of Weight SafeNat "grams")

-- The three places.
def column [auto part: Json.Codec a] (field: Field r a) (value: a): Text := "${field.at} = ${Json.encodeText value}"

def input [auto whole: Json.Codec r] [auto part: Json.Codec a] (field: Field r a) (record: r): Text :=
  "<input name=\"${field.at}\" value=${((field.get record).map Json.encodeText).getOrElse "\"\""}>"

def problemAt (field: Field r a) (problems: List (Text, Text)): Option Text := problems.lookup field.at

def parcel: Parcel := { owner = "ada", sender = "bob", weight = { grams = 1200 }, note = None }

def main(): {IO} () :=
  IO.print (column Parcel.owner' "ada")
  IO.print (input Parcel.grams' parcel)
  IO.print (input Parcel.note' parcel)
  IO.print "${problemAt Parcel.grams' [("owner", "expected text"), ("weight_g.grams", "expected a whole number")]}"
  IO.print "${Parcel.owner'.get parcel} ${Parcel.grams'.get parcel}"
