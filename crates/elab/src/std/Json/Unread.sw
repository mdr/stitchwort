import Described.Shape (SList, SOption, SNotNull, SByHand, SMap, SRecord, SUnion, SRef, SAny)

-- Which keys of some JSON a type doesn't read: `Json.unread`. It goes through
-- the shape as `Json.toData` does, and lists what that skips.

--| A key's path, in the object that `inside` leads to: `destination.city`.
def Json.Unread.key (inside name: Text): Text := if inside == "" then name else "${inside}.${name}"

--| Whether an object with an entry is anywhere in the JSON: whether there is
--| a key that could be skipped.
def Json.Unread.hasKey: (json: Json) → Bool := matches
  | JObject entries => !entries.isEmpty
  | JList items => Json.Unread.anyHasKey items

--| [`Json.Unread.hasKey`] of any of the items.
def Json.Unread.anyHasKey: (items: List Json) → Bool
  | [] => False
  | [item, ..rest] => Json.Unread.hasKey item || Json.Unread.anyHasKey rest

--| What is said of the JSON at `inside` that a codec by hand reads for
--| itself.
def Json.Unread.unseen (inside: Text): Text := if inside == "" then "(read by hand)" else "${inside} (read by hand)"

--| The keys that reading `json` by this `shape` skips, with their paths from
--| `inside`, where `json` is. A value that isn't of the shape has none.
--| `hand` says that a codec by hand is given what is read, so that of
--| free-form JSON in it nothing is known ([`Json.Unread.unseen`]).
@[noReceiver]
def Json.Unread.inJson (scope: Described.Scope) (hand: Bool) (inside: Text):
    (shape: Described.Shape) → (json: Json) → List Text
  | SList item, JList items => Json.Unread.inItems scope hand "${inside}[]" (scope.resolve item) items
  | SOption (SRef name), JObject entries => Json.Unread.inObject scope hand inside (scope.resolve (SRef name)) entries
  | SOption item, json =>
    if Json.nullable item then
      match json with
        | JList [value] => Json.Unread.inJson scope hand inside item value
        | _ => []
    else Json.Unread.inJson scope hand inside item json
  | SNotNull item, json => Json.Unread.inJson scope hand inside item json
  | SByHand item, json => Json.Unread.inJson scope True inside item json
  | SAny, json => [if hand && Json.Unread.hasKey json => Json.Unread.unseen inside]
  | SMap _ item, JObject entries => Json.Unread.inEntries scope hand "${inside}[]" (scope.resolve item) entries
  | shape, JObject entries => Json.Unread.inObject scope hand inside shape entries
  | _, _ => []

--| [`Json.Unread.inJson`] for the entries of a record or a union.
@[noReceiver]
def Json.Unread.inObject (scope: Described.Scope) (hand: Bool) (inside: Text)
    (shape: Described.Shape) (entries: List (Text, Json)):
    List Text :=
  match shape with
    | SRecord _ fields => Json.Unread.inFields (scope.inside shape) hand inside None fields entries
    | SUnion _ tag alts =>
      match entries.lookup tag with
        | Some (JText case) =>
          match Json.altFor tag case alts with
            | Some (_, alt) => Json.Unread.inFields (scope.inside shape) hand inside (Some tag) alt.fields entries
            | None => []
        | _ => []
    | _ => []

@[noReceiver]
def Json.Unread.inItems (scope: Described.Scope) (hand: Bool) (inside: Text) (item: Described.Shape):
    (items: List Json) → List Text
  | [] => []
  | [json, ..rest] => Json.Unread.inJson scope hand inside item json ++ Json.Unread.inItems scope hand inside item rest

@[noReceiver]
def Json.Unread.inEntries (scope: Described.Scope) (hand: Bool) (inside: Text) (item: Described.Shape):
    (entries: List (Text, Json)) → List Text
  | [] => []
  | [(_, json), ..rest] =>
    Json.Unread.inJson scope hand inside item json ++ Json.Unread.inEntries scope hand inside item rest

--| The entries that are none of `fields` nor the union's `tag`, and what is
--| skipped inside those that are. As in [`Json.toFound`], a field that is an
--| option has its value there as it is, unless it is [`Json.boxed`].
@[noReceiver]
def Json.Unread.inFields (scope: Described.Scope) (hand: Bool) (inside: Text)
    (tag: Option Text) (fields: List Described.Field):
    (entries: List (Text, Json)) → List Text
  | [] => []
  | [(key, json), ..rest] =>
    let here := match fields.find (.name == key) with
      | None => if tag == Some key then [] else [Json.Unread.key inside key]
      | Some field =>
        let below := Json.Unread.key inside key
        if Json.boxed field then Json.Unread.inJson scope hand below field.shape json
        else
          match field.shape with
            | SOption item => Json.Unread.inJson scope hand below (scope.resolve item) json
            | shape => Json.Unread.inJson scope hand below (scope.resolve shape) json
    here ++ Json.Unread.inFields scope hand inside tag fields rest

--| The keys in some JSON text that reading it as an `a` skips, in order and
--| each once, and the places where a codec by hand hides them; or why it doesn't read as one ([`Json.Error.message`]). For a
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
--|
--| It sees through a codec by hand ([`Json.Codec.via`]) over a type that is
--| described, a marked record say. Of one that is given `Json`, and picks
--| out what it needs, nobody can tell what it skips. The list then says so,
--| `customer (read by hand)`, where the text has a key there: `Ok []` is
--| never said of what wasn't looked at. A test that knows of it has that
--| line in its list. (The items of a list of `Json.Tried` are such a place;
--| its doc shows how to ask of them too.)
def Json.unread (a: Type) [auto codec: Json.Codec a] (text: Text): Result (List Text) Text :=
  match (Json.parse text, (Json.decodeText text: Result a Json.Error)) with
    | (Ok json, Ok _) => Ok (Json.Unread.inJson Described.Scope.empty False "" codec.described.shape json).unique
    | (_, Err error) => Err error.message
    | (Err error, _) => Err error.message
