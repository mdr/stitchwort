-- An automatic proof whose proposition mentions something the call hasn't
-- settled yet waits for it: a getter section waiting for its record's
-- type, and an instance built from other instances (SW-8061).
namespace AutoWaits

import Std (FieldOf, Text, auto)

type Parcel = { id: Nat, owner: Text }

type Change (row: Type) = { name: Text, apply: row → row }

--| A change to one of the row's own fields, not a field of a field.
def to (field: FieldOf row a) [auto plain: field.steps.length = 1] (x: a): Change row :=
  { name = Text.joinWith (field.steps.map .name) ".", apply = r => field.put r x }

type Shape (row: Type) = { names: List Text }

def Shape.of: Shape row := { names = [] }

def Shape.with (shape: Shape row) (field: FieldOf row a) [auto plain: field.steps.length = 1]: Shape row :=
  { names = shape.names ++ field.steps.map .name }

-- The section's record is known only from the type expected of the call.
def shape: Shape Parcel := Shape.of |> .with (.id) |> .with (.owner)

def changes: List (Change Parcel) := [to (.owner) "eve", to (.id) 3]

def one: Change Parcel := to (.owner) "eve"

test "the sections are fields" := shape.names == ["id", "owner"] && changes.map .name == ["owner", "id"]

interface Stored (a: Type) = { kind: Nat }

instance Stored.nat: Stored Nat := { kind = 1 }

instance Stored.text: Stored Text := { kind = 2 }

instance Stored.option [auto item: Stored a]: Stored (Option a) := { kind = item.kind }

interface Given (a: Type) = { kinds: List Nat }

def Given.one [auto stored: Stored a]: Given a := { kinds = [stored.kind] }

instance Given.nat: Given Nat := Given.one

instance Given.text: Given Text := Given.one

instance Given.option [auto item: Stored a]: Given (Option a) := Given.one

instance Given.pair [auto left: Given a] [auto right: Given b]: Given (a, b) := { kinds = left.kinds ++ right.kinds }

type Written (input: Type) = { text: Text, given: Given input }

def Written.count (written: Written input): Nat := written.given.kinds.length

def written [auto given: Given input] (text: Text): Written input := { text, given }

type Checked (input: Type) = {
  written: Written input,
  wanted: Nat,
  fits: written.count = wanted
}

--| A text with the number of values it takes, checked against its input's.
def checked (written: Written input) (wanted: Nat) [auto fits: written.count = wanted]: Checked input :=
  { written, wanted, fits }

def single: Checked Nat := checked (written "a") 1

-- The pair's instance is built from two, found after the proof is asked for.
def double: Checked (Nat, Text) := checked (written "b") 2

-- An instance of an instance of an instance.
def nested: Checked ((Nat, Option Text), (Text, Nat)) := checked (written "c") 4

test "the counts are the inputs'" := single.wanted + double.wanted + nested.written.count == 7
