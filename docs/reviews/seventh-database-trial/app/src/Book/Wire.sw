namespace Book.Wire

import Std (Bool, Instant, Json, List, Map, Nat, Option, Result, SafeNat, Text)
import Std.Json (JBool, JNull, JObject)
import Book.Data (Address, Contact, Latest, Role)

--| What a PATCH says of one field: nothing, that it is cleared, or its new
--| value. In JSON: the key is left out, it is null, or it holds the value.
type Change (a: Type) = | Keep | Clear | Set (value: a)

-- What stands for `Keep` in JSON. A field's default is kept as the JSON it
-- is written as, and read back from it when the key is left out, so `Keep`
-- must be written as something, and as something that isn't `Clear`'s null.
-- A client that sends it changes nothing.
def Change.kept: Json := JObject [("keep", JBool True)]

instance Change.json [auto inner: Json.Codec a]: Json.Codec (Change a) :=
  Json.Codec.via
    (match
      | Keep => Change.kept
      | Clear => JNull
      | Set value => Json.encode value)
    (match
      | JNull => Ok Clear
      | json =>
        if json == Change.kept then Ok Keep else ((Json.decode json: Result a Json.Error).map Set).mapError .message)

--| The field after the change.
def Change.on (change: Change a) (old: Option a): Option a := match change with
  | Keep => old
  | Clear => None
  | Set value => Some value

@[json]
type NewPerson = { name: Text }

@[json]
type SignedUp = { @[json.digits] id: Nat, name: Text, token: Text }

@[json]
type NewTeam = { name: Text }

@[json]
type TeamOut = { @[json.digits] id: Nat, name: Text, role: Role }

@[json]
type NewMember = { person: SafeNat, role: Role }

@[json]
type MemberOut = { @[json.digits] person: Nat, name: Text, role: Role }

@[json]
type AddressBody = {
  label: Text,
  street: Text,
  city: Text,
  postcode: Option Text,
  country: Text
}

@[json]
type NewContact = {
  name: Text,
  email: Option Text,
  phone: Option Text,
  note: Text := "",
  addresses: List AddressBody := []
}

--| `version` is the version of the contact that the change was made from.
@[json]
type ContactPatch = {
  version: SafeNat,
  name: Change Text := Keep,
  email: Change Text := Keep,
  phone: Change Text := Keep,
  note: Change Text := Keep,
  addresses: Change (List AddressBody) := Keep
}

@[json]
type ContactOut = {
  @[json.digits] id: Nat,
  @[json.digits] team: Nat,
  name: Text,
  email: Option Text,
  phone: Option Text,
  note: Text,
  addresses: List AddressBody,
  made: Instant,
  changed: Instant,
  @[json.digits] version: Nat
}

@[json]
type Page = { contacts: List ContactOut, next: Option Text }

--| One thing wrong with a contact: the field and why.
@[json]
type Fault = { field: Text, why: Text }

--| What is wrong with one row of an import, counting from 0.
@[json]
type RowFault = { @[json.digits] row: Nat, field: Text, why: Text }

@[json]
type Imported = { @[json.digits] ids: List Nat }

@[json]
type LatestOut = { @[json.digits] id: Nat, name: Text, changed: Instant }

@[json]
type TeamReport = {
  @[json.digits] team: Nat,
  name: Text,
  @[json.digits] contacts: Nat,
  @[json.digits] withEmail: Nat,
  latest: Option LatestOut
}

def Address.body (address: Address): AddressBody := {
  label = address.label,
  street = address.street,
  city = address.city,
  postcode = address.postcode,
  country = address.country
}

def Contact.out (contact: Contact) (addresses: List Address): ContactOut := {
  id = contact.id,
  team = contact.team,
  name = contact.name,
  email = contact.email,
  phone = contact.phone,
  note = contact.note,
  addresses = addresses.map Address.body,
  made = contact.made,
  changed = contact.changed,
  version = contact.version
}

def tooLong (field: Text) (most: Nat) (text: Text): List Fault := [
  if text.length > most => { field, why = "at most ${most} characters" },
  if text.contains "\u{0}" => { field, why = "holds a character that can't be kept (U+0000)" }
]

def blank (field text: Text): List Fault := [if text.trim.isEmpty => { field, why = "must not be blank" }]

def notEmail (email: Text): Bool := match email.splitOn "@" with
  | [name, host] => name.isEmpty || !host.contains "." || email.contains " "
  | _ => True

def AddressBody.faults (address: AddressBody) (at: Nat): List Fault :=
  let field := (name: Text) => "addresses[${at}].${name}"
  [
    ..blank (field "label") address.label,
    ..tooLong (field "label") 50 address.label,
    ..tooLong (field "street") 200 address.street,
    ..tooLong (field "city") 100 address.city,
    ..tooLong (field "postcode") 20 (address.postcode.getOrElse ""),
    ..tooLong (field "country") 100 address.country
  ]

--| Everything wrong with a contact as it is given, before the database is asked.
def NewContact.faults (new: NewContact): List Fault := [
  ..blank "name" new.name,
  ..tooLong "name" 200 new.name,
  ..new.email.toList.flatMap (email =>
    [if notEmail email => { field = "email", why = "isn't an e-mail address" }, ..tooLong "email" 254 email]),
  ..tooLong "phone" 50 (new.phone.getOrElse ""),
  ..tooLong "note" 20000 new.note,
  if new.addresses.length > 20 => { field = "addresses", why = "at most 20" },
  ..(new.addresses.mapWithIndex (at address => address.faults at)).concat
]

test "a patch tells null from left out" :=
  let read := (text: Text) =>
    ((Json.decodeText text: Result ContactPatch Json.Error).map (patch =>
      (patch.email.on (Some "old"), patch.phone.on (Some "old"), patch.note.on (Some "old"))))
  read "{\"version\":1,\"email\":null,\"phone\":\"7\"}" == Ok (None, Some "7", Some "old")
