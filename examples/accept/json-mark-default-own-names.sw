-- A default of a marked type may have names in it that an earlier field has too,
-- where they mean something else: a record's label, a name bound inside the
-- default, a word of a text (SW-8464). Only a use of the field itself is
-- refused (`reject/json-mark-default-from-field.sw`).
import Std (Json, List, Option, Result, SafeNat, Text)

@[json]
type Shelf = { name: Text, count: SafeNat }

@[json]
type Shop = { name: Text, shelves: List Shelf := [{ name = "bin", count = 1 }] }

@[json]
type Lambda = { n: SafeNat, more: List SafeNat := [1, 2].map (n => n) }

@[json]
type Arm = {
  n: SafeNat,
  first: SafeNat := match ([1, 2]: List SafeNat) with
    | [n, .._] => n
    | [] => 0
}

@[json]
type Let = { n: SafeNat, other: SafeNat := (let n := 3; n) }

@[json]
type Title = { name: Text, title: Text := "a name here" }

@[json]
type Member = {
  name: Text,
  title: Text := ({ name = "x", count = 1 }: Shelf).name
}

def shop: Result Shop Json.Error := Json.decodeText "{\"name\":\"Desk\"}"

test "a default with a label of an earlier field's name is what a reader fills in" :=
  shop.toOption.map (.shelves) == Some [{ name = "bin", count = 1 }]
