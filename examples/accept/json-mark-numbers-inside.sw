-- `@[json.text]` and `@[json.digits]` on a field say how each plain `Nat` and
-- `Int` in its type is written, wherever the type holds it as a value.

import Std (Int, Json, List, Map, Nat, Option, Result, SafeNat, Text)

type Pence = Nat

@[json]
type Page (a: Type) = { items: List a, total: SafeNat }

@[json]
type Ledger = {
  @[json.digits] entries: List Nat,
  @[json.text] balance: Option Int,
  @[json.digits] rows: List (List Int),
  @[json.text] held: Map Nat Nat,
  @[json.digits] page: Page Nat,
  @[json.digits] price: Pence
}

def Ledger.sample: Ledger := {
  entries = [9007199254740993, 2],
  balance = Some (-9007199254740993),
  rows = [[1, -2], []],
  held = Map.fromList [(7, 1)],
  page = { items = [3], total = 1 },
  price = 120
}

def Ledger.text: Text :=
  "{\"entries\":[9007199254740993,2],\"balance\":\"-9007199254740993\",\"rows\":[[1,-2],[]],\"held\":{\"7\":\"1\"},\"page\":{\"items\":[3],\"total\":1},\"price\":120}"

test "numbers inside a field's type are written as its attribute says" := Json.encodeText Ledger.sample == Ledger.text

test "and are read back" :=
  (Json.decodeText Ledger.text: Result Ledger Json.Error).map Json.encodeText == Ok Ledger.text

test "the outline says which" :=
  Json.outline Ledger
    == "{entries: [Nat], balance?: \"Int\", rows: [[Int]], held: {\"Nat\": \"Nat\"}, page: {items: [Nat], total: SafeNat}, price: Nat}"

-- Each field speaks for itself, beside a type's parameter too.
@[json]
type Counted (a: Type) = {
  value: a,
  @[json.digits] counts: List Nat,
  @[json.text] sizes: List Nat
}

test "two forms in one type" :=
  Json.encodeText ({ value = "a", counts = [1], sizes = [2] }: Counted Text)
    == "{\"value\":\"a\",\"counts\":[1],\"sizes\":[\"2\"]}"

-- That such a field is read back follows from its number's codec, as for a
-- list of any type.
@[json]
type Tally = { name: Text, @[json.digits] counts: List Nat }

theorem Tally.faithful: Json.IsFaithful Tally :=
  let counts := Json.faithfulList Json.faithfulDigits
  {
    whole = byComputing,
    fits = (scope tally => rewrite counts.fits (scope.inside (Json.shapeOf Tally)) tally.counts),
    back = (tally => rewrite counts.back tally.counts)
  }
