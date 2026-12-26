import Described.Shape (SList, SOption, SNotNull, SMap, SRecord, SUnion, SRef)

-- Which keys of some JSON a type doesn't read: `Json.unread`. It goes through
-- the shape as `Json.toData` does, and lists what that skips.

--| A key's path, in the object that `inside` leads to: `destination.city`.
def Json.Unread.key (inside name: Text): Text := if inside == "" then name else "${inside}.${name}"

--| The keys that reading `json` by this `shape` skips, with their paths from
--| `inside`, where `json` is. A value that isn't of the shape has none.
@[noReceiver]
def Json.Unread.inJson (scope: Described.Scope) (inside: Text): (shape: Described.Shape) → (json: Json) → List Text
  | SList item, JList items => Json.Unread.inItems scope "${inside}[]" (scope.resolve item) items
  | SOption (SRef name), JObject entries => Json.Unread.inObject scope inside (scope.resolve (SRef name)) entries
  | SOption item, json =>
    if Json.nullable item then
      match json with
        | JList [value] => Json.Unread.inJson scope inside item value
        | _ => []
    else Json.Unread.inJson scope inside item json
  | SNotNull item, json => Json.Unread.inJson scope inside item json
  | SMap _ item, JObject entries => Json.Unread.inEntries scope "${inside}[]" (scope.resolve item) entries
  | shape, JObject entries => Json.Unread.inObject scope inside shape entries
  | _, _ => []

--| [`Json.Unread.inJson`] for the entries of a record or a union.
@[noReceiver]
def Json.Unread.inObject (scope: Described.Scope) (inside: Text) (shape: Described.Shape) (entries: List (Text, Json)):
    List Text :=
  match shape with
    | SRecord _ fields => Json.Unread.inFields (scope.inside shape) inside None fields entries
    | SUnion _ tag alts =>
      match entries.lookup tag with
        | Some (JText case) =>
          match Json.altFor tag case alts with
            | Some (_, alt) => Json.Unread.inFields (scope.inside shape) inside (Some tag) alt.fields entries
            | None => []
        | _ => []
    | _ => []

@[noReceiver]
def Json.Unread.inItems (scope: Described.Scope) (inside: Text) (item: Described.Shape): (items: List Json) → List Text
  | [] => []
  | [json, ..rest] => Json.Unread.inJson scope inside item json ++ Json.Unread.inItems scope inside item rest

@[noReceiver]
def Json.Unread.inEntries (scope: Described.Scope) (inside: Text) (item: Described.Shape):
    (entries: List (Text, Json)) → List Text
  | [] => []
  | [(_, json), ..rest] => Json.Unread.inJson scope inside item json ++ Json.Unread.inEntries scope inside item rest

--| The entries that are none of `fields` nor the union's `tag`, and what is
--| skipped inside those that are. As in [`Json.toFound`], a field that is an
--| option has its value there as it is, unless it is [`Json.boxed`].
@[noReceiver]
def Json.Unread.inFields (scope: Described.Scope) (inside: Text) (tag: Option Text) (fields: List Described.Field):
    (entries: List (Text, Json)) → List Text
  | [] => []
  | [(key, json), ..rest] =>
    let here := match fields.find (.name == key) with
      | None => if tag == Some key then [] else [Json.Unread.key inside key]
      | Some field =>
        let below := Json.Unread.key inside key
        if Json.boxed field then Json.Unread.inJson scope below field.shape json
        else
          match field.shape with
            | SOption item => Json.Unread.inJson scope below (scope.resolve item) json
            | shape => Json.Unread.inJson scope below (scope.resolve shape) json
    here ++ Json.Unread.inFields scope inside tag fields rest

--| The keys in some JSON text that reading it as an `a` skips, in order and
--| each once, or why it doesn't read as one ([`Json.Error.message`]). For a
--| test on an answer copied from an API's manual:
--|
--|   import Std (Json, Option, SafeNat, Text)
--|
--|   @[json]
--|   type Parcel = { id: Text, @[json.name "delivered_at"] deliveredAt: Option Text }
--|
--|   def shown: Text := "{\"id\":\"shp_001\",\"delivered_at\":\"2026-12-24\",\"notes\":null}"
--|
--|   test "what we leave alone" := Json.unread Parcel shown == Ok ["notes"]
--|
--| A key that a type doesn't have is no error, and an `Option` may be
--| missing, so a misspelt name of an optional field is read as `None` for
--| ever. This list is where it shows: with `deliverd_at` in the type above,
--| `delivered_at` is in it. A field that is a record has its keys with a
--| dot, `destination.city`, and a list's items and a map's values are all
--| `[]`: `items[].weight`.
def Json.unread (a: Type) [auto codec: Json.Codec a] (text: Text): Result (List Text) Text :=
  match (Json.parse text, (Json.decodeText text: Result a Json.Error)) with
    | (Ok json, Ok _) => Ok (Json.Unread.inJson Described.Scope.empty "" codec.described.shape json).unique
    | (_, Err error) => Err error.message
    | (Err error, _) => Err error.message
