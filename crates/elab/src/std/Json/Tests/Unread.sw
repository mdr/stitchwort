@[json]
type Json.Tests.Unread.Place = { city: Text, code: Option Text }

@[json, json.names "snake_case"]
type Json.Tests.Unread.Parcel = {
  id: Text,
  @[json.name "delivery_at"] deliveredAt: Option Text,
  sentTo: Json.Tests.Unread.Place,
  others: List Json.Tests.Unread.Place := [],
  byDay: Map Text Json.Tests.Unread.Place := Map.empty,
  spare: Option (Option Json.Tests.Unread.Place) := None,
  twice: Option (Option Json.Tests.Unread.Place),
  raw: Option Json
}

@[json, json.tag "kind", json.names "snake_case"]
type Json.Tests.Unread.Event =
  | Sent (weightGrams: SafeNat)
  | Held (inside: List Json.Tests.Unread.Event) (place: Option Json.Tests.Unread.Place)
  | @[json.other] Other (word: Text)

@[json]
type Json.Tests.Unread.Page (a: Type) = { data: List a, next: Option Text }

def Json.Tests.Unread.parcel (more: Text): Result (List Text) Text :=
  Json.unread Json.Tests.Unread.Parcel "{\"id\":\"a\",\"sent_to\":{\"city\":\"b\"}${more}}"

test "Json.unread: a key that no field has, and a misspelt name of an optional field" :=
  Json.Tests.Unread.parcel "" == Ok []
    ∧ Json.Tests.Unread.parcel ",\"delivered_at\":\"x\",\"notes\":null" == Ok ["delivered_at", "notes"]

test "Json.unread: inside records, lists, maps and options, each path once" :=
  let place := "{\"city\":\"b\",\"zip\":1}"
  [
        ",\"others\":[${place},${place}]",
        ",\"by_day\":{\"mon\":${place},\"tue\":${place}}",
        ",\"spare\":[${place}]",
        ",\"twice\":${place}",
        ",\"raw\":${place}"
      ].map Json.Tests.Unread.parcel
    == [Ok ["others[].zip"], Ok ["by_day[].zip"], Ok ["spare.zip"], Ok ["twice.zip"], Ok []]

test "Json.unread: a type with constructors, inside itself, and what an unknown one drops" :=
  let read := (text: Text) =>
    Json.unread (Json.Tests.Unread.Page Json.Tests.Unread.Event) "{\"data\":[${text}],\"n\":1}"
  [
    read "{\"kind\":\"sent\",\"weight_grams\":1,\"weight\":2}",
    read
        "{\"kind\":\"held\",\"inside\":[{\"kind\":\"sent\",\"weight_grams\":1,\"by\":2}],\"place\":{\"city\":\"a\",\"x\":1}}",
    read "{\"kind\":\"lost\",\"by\":2}"
  ]
    == [Ok ["data[].weight", "n"], Ok ["data[].inside[].by", "data[].place.x", "n"], Ok ["data[].by", "n"]]

test "Json.unread: a text that doesn't read as the type says why" :=
  Json.unread Json.Tests.Unread.Place "{\"town\":\"x\"}" == Err "missing field \"city\""
    ∧ (Json.unread Json.Tests.Unread.Place "{").isErr
