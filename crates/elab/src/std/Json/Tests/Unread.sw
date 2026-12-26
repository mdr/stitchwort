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

--| A customer as Stripe writes one: its id, or an object with the id in it.
type Json.Tests.Unread.Customer = { id: Text }

instance Json.Tests.Unread.Customer.json: Json.Codec Json.Tests.Unread.Customer :=
  Json.Codec.viaExplained (customer => Json.JText customer.id) (match
    | Json.JText id => Ok { id }
    | json => (Json.decode json: Result Json.Tests.Unread.Place Json.Error).map (found => { id = found.city }))

--| A place in an object of its own, which the type doesn't want.
@[json]
type Json.Tests.Unread.Wrapped = { object: Json.Tests.Unread.Place }

def Json.Tests.Unread.unwrapped: Json.Codec Json.Tests.Unread.Place :=
  Json.Codec.via (object => { object }: Json.Tests.Unread.Place → Json.Tests.Unread.Wrapped) (held => Ok held.object)

--| How many entries a map of free-form JSON has.
type Json.Tests.Unread.Count = { entries: Nat }

instance Json.Tests.Unread.Count.json: Json.Codec Json.Tests.Unread.Count :=
  Json.Codec.via (_ => Map.empty: Json.Tests.Unread.Count → Map Text Json) (entries => Ok { entries = entries.size })

@[json]
type Json.Tests.Unread.Charge = {
  customer: Option Json.Tests.Unread.Customer,
  payers: List Json.Tests.Unread.Customer := [],
  @[json.as Json.Tests.Unread.unwrapped] place: Option Json.Tests.Unread.Place,
  counted: Option Json.Tests.Unread.Count
}

test "Json.unread: says where a codec by hand hides what it reads, and sees through one over a record" :=
  let read := Json.unread Json.Tests.Unread.Charge
  let object := "{\"city\":\"c\",\"zip\":1}"
  [
    read "{\"customer\":\"c\",\"payers\":[\"d\"],\"counted\":{}}",
    read "{\"customer\":null}",
    read "{\"customer\":${object}}",
    read "{\"payers\":[\"d\",${object},${object}]}",
    read "{\"place\":{\"object\":${object},\"more\":1}}",
    read "{\"counted\":{\"a\":{\"b\":1}}}",
    Json.unread Json.Tests.Unread.Customer object
  ]
    == [
      Ok [],
      Ok [],
      Ok ["customer (read by hand)"],
      Ok ["payers[] (read by hand)"],
      Ok ["place.object.zip", "place.more"],
      Ok ["counted[] (read by hand)"],
      Ok ["(read by hand)"]
    ]
