-- A getter section where a `FieldOf` is expected is the field itself: its
-- name, its getter and its setter together (docs/syntax.md, "A section as
-- a field").
namespace FieldValue

import Std (FieldOf, Json, SafeNat)

@[json]
type Weight = { grams: SafeNat }

@[json]
type Parcel = {
  owner: Text,
  sender: Text,
  @[json.name "weight_g"] weight: Weight,
  note: Option Text
}

def parcel: Parcel := { owner = "ada", sender = "bob", weight = { grams = 1200 }, note = None }

def heading (field: FieldOf Parcel a): Text := field.at

test "a field knows its name, and a field of a field both" :=
  heading (.owner) == "owner" ∧ heading (.weight.grams) == "weight.grams" ∧ heading (.note) == "note"

def owner: FieldOf Parcel Text := .owner

test "it reads and replaces the field it names" :=
  owner.get parcel == "ada" ∧ (owner.put parcel "eve").owner == "eve" ∧ (owner.put parcel "eve").sender == "bob"

def grams: FieldOf Parcel SafeNat := .weight.grams

test "a field of a field replaces the inner one only" :=
  (grams.put parcel 5).weight.grams == 5 ∧ (grams.put parcel 5).owner == "ada"

test "its place, and so the name a format gives it" :=
  grams.steps.map .place == [2, 0] ∧ grams.namesIn (Json.shapeOf Parcel) == Some ["weight_g", "grams"]

-- The laws come with it, so a theorem about any field needs no condition.
theorem putThenGet ∀ (field: FieldOf r a) (record: r) (x: a): field.get (field.put record x) = x :=
  field.putGet record x

-- A proof computes through a field's parts, for any record.
theorem ownerReads ∀ (p: Parcel): owner.get p = p.owner := byComputing

theorem gramsReads ∀ (p: Parcel): grams.get p = p.weight.grams := byComputing

theorem gramsReplaces ∀ (p: Parcel) (n: SafeNat): (grams.put p n).weight.grams = n := byComputing

-- The record is told by a later argument: the section waits for it.
def read (field: FieldOf r a) (record: r): a := field.get record

test "the record may be known only from what follows" := read (.sender) parcel == "bob"

-- A record with a parameter.
type Box (a: Type) = { item: a, count: Nat }

def itemOf (box: Box a): FieldOf (Box a) a := .item

test "a field of a record with a parameter" :=
  ((itemOf { item = "x", count = 2 }).put { item = "x", count = 2 } "y").item == "y"

-- A nickname for the type is still the type.
def Column (r a: Type): Type := FieldOf r a

def sender: Column Parcel Text := .sender

test "through a nickname" := sender.at == "sender"

-- A record that mentions itself has no eta; its fields are fields all the same.
type Chain = { label: Text, rest: Option Chain }

def label: FieldOf Chain Text := .label

test "a field of a record that holds its own type" := (label.put { label = "a", rest = None } "b").label == "b"

-- A local variable called `byComputing` doesn't reach the field's proofs.
def ownerBeside (byComputing: Nat): FieldOf Parcel Text := .owner

test "beside a local called byComputing" := (ownerBeside 1).at == "owner"

-- Where a function is expected, a section is the function it always was.
test "a section is still a function elsewhere" :=
  [parcel].map .owner == ["ada"] ∧ [parcel].map (.weight.grams) == [1200]
