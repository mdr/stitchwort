import Std (Described, Http, IO, Json, List, Nat, Option, Result, SafeNat, Text, Throw)
import Std.Described.Shape (SRecord, SList)
import Std.Json (JObject, JList, JText)
import Std.Json.Error (Mismatch)
import Std.Json.Step (AtKey, AtIndex)

@[json]
type Ask = { postcode: Text, grams: SafeNat }

@[json]
type Span = {
  start: SafeNat,
  finish: SafeNat,
  ordered: start.value < finish.value,
  sameDay: finish.value ≤ 1440
}

@[json]
type Booking = { ask: Ask, when: Span, stops: List Ask }

--| Every place where `json` isn't laid out as `shape`: a record's fields
--| each on their own, a list's items each on their own, anything else as
--| `Json.toData` finds it. `fuel` bounds the depth.
def problems (fuel: Nat) (scope: Described.Scope) (shape: Described.Shape) (json: Json): List Json.Error :=
  match fuel with
    | 0 => []
    | Succ fuel =>
      match (scope.resolve shape, json) with
        | (SRecord name fields, JObject entries) =>
          let inside := scope.inside (SRecord name fields)
          fields.flatMap (field =>
            match entries.lookup field.name with
              | Some value => (problems fuel inside field.shape value).map (.under (AtKey field.name))
              | None =>
                match (field.default, field.shape) with
                  | (None, Described.Shape.SOption _) => []
                  | (None, _) => [Mismatch [] "missing field \"${field.name}\""]
                  | _ => [])
        | (SList item, JList items) =>
          items.withIndex.flatMap (pair => (problems fuel scope item pair.snd).map (.under (AtIndex pair.fst)))
        | (other, _) =>
          match Json.toData scope other json with
            | Ok _ => []
            | Err error => [error]

--| What the mark would write beside `Span`'s reader: each rule asked on
--| its own, of fields that have all been read.
def Span.rules (start finish: SafeNat): List (Text, Text) :=
  (if start.value < finish.value then [] else [("ordered", "`Span` needs start.value < finish.value")])
    ++ (if finish.value ≤ 1440 then [] else [("sameDay", "`Span` needs finish.value ≤ 1440")])

--| Every refusal of `text` as an `a`, at most `most` of them.
def refusals (a: Type) [auto codec: Json.Codec a] (most: Nat) (text: Text): List Text := match Json.parse text with
  | Err error => [error.message]
  | Ok json => (problems 64 Described.Scope.empty codec.described.shape json).take most |> .map (.message)

def body (found: List Text): Text :=
  (JObject [
    ("code", JText "bad_body"),
    ("message", JText "${found.length} things are wrong with the body"),
    ("details", JObject [("problems", JList (found.map JText))])
  ]).toText

def main(): {IO} () :=
  IO.print (body (refusals Ask 20 "{\"postcode\": 7, \"grams\": \"heavy\"}"))
  IO.print (body (refusals Ask 20 "{}"))
  IO.print
    (body
      (refusals Booking 20
          "{\"ask\": {\"postcode\": 7, \"grams\": 1}, \"when\": {\"start\": 1500, \"finish\": \"late\"}, \"stops\": [{\"postcode\": \"EH1\", \"grams\": 2}, {\"grams\": -1}]}"))
  IO.print (body (refusals Booking 2 "{\"ask\": {}, \"when\": {}, \"stops\": 3}"))
  IO.print "${Span.rules 1500 1450}"
