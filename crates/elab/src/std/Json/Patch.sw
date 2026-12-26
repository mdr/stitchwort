import Json.Patch (LeftOut, Null, Value)
import Described.Shape (SOption, SNotNull)

-- What the body of a PATCH says of one field of a record: a key may be left
-- out, `null` or a value, and each means something else. `Json.Patch` is
-- for a field that can be cleared, `Json.Replace` for one that can't.

--| What a request to change a record says of a field that may be empty (an
--| `Option` in the record): the key is left out, so the field stays as it
--| is; it is `null`, so the field is cleared; or it is a value, the field's
--| new one. [`Json.Patch.on`] applies it to the field:
--|
--| ```stitchwort
--|   import Std (Json, Option, Result, Text)
--|
--|   type Contact = { name: Text, email: Option Text }
--|
--|   @[json]
--|   type ContactPatch = { name: Json.Replace Text, email: Json.Patch Text }
--|
--|   def Contact.changed (contact: Contact) (patch: ContactPatch): Contact :=
--|     { name = patch.name.on contact.name, email = patch.email.on contact.email }
--|
--|   test "null clears the email, and a key left out changes nothing" :=
--|     let contact: Contact := { name = "Bea", email = Some "bea@example.org" }
--|     (Json.decodeText "{\"email\":null}": Result ContactPatch Json.Error).map contact.changed
--|       == Ok { name = "Bea", email = None }
--| ```
--|
--| A field of a marked type needs no default for this: a key left out is
--| `LeftOut`, and `LeftOut` is written as no key. The default `:= LeftOut`
--| may be given all the same, to build a patch in a program without naming
--| every field, and changes nothing in the JSON. Outside a record's field
--| there is no key to leave out: there `LeftOut` is `null`, `Null` is
--| `[null]` and a value is in a list of one, as an option of an option is.
type Json.Patch (a: Type) = | LeftOut | Null | Value (value: a)

--| The field's value after the patch, from its `current` one: that if the
--| key was left out, none if it was `null`, and otherwise the value given.
def Json.Patch.on: (patch: Json.Patch a) → (current: Option a) → Option a
  | LeftOut, current => current
  | Null, _ => None
  | Value value, _ => Some value

--| The patch as an option of an option, which has its JSON: `None` is the
--| key left out, `Some None` is `null`.
def Json.Patch.toOption: (patch: Json.Patch a) → Option (Option a)
  | LeftOut => None
  | Null => Some None
  | Value value => Some (Some value)

--| The patch with this [`Json.Patch.toOption`].
def Json.Patch.ofOption: (option: Option (Option a)) → Json.Patch a
  | None => LeftOut
  | Some None => Null
  | Some (Some value) => Value value

--| A field of this type is no key, `null` or the value's JSON.
instance Json.Patch.instJsonCodec [auto codec: Json.Codec a]: Json.Codec (Json.Patch a) :=
  let options: Json.Codec (Json.Patch a) :=
    Json.Codec.via Json.Patch.toOption (option => Ok (Json.Patch.ofOption option))
  { described = { options.described | shape = SOption (SOption codec.described.shape) } }

--| What a request to change a record says of a field that always has a
--| value, such as a name: the key is left out, so the field stays as it is,
--| or it is the field's new value. `null` is refused, with a message that
--| names the field: `name: null isn't a value here: …`. Otherwise it is as
--| [`Json.Patch`], whose doc has an example of both. The outline and an
--| OpenAPI document say that the key may be left out, and not that it may
--| be `null`.
type Json.Replace (a: Type) = | LeftOut | Value (value: a)

--| The field's value after the change, from its `current` one: that if the
--| key was left out, and otherwise the value given.
def Json.Replace.on: (change: Json.Replace a) → (current: a) → a
  | Json.Replace.LeftOut, current => current
  | Json.Replace.Value value, _ => value

--| The change as an option of an option, which has its JSON: `None` is the
--| key left out. `Some None` would be `null`, and is never given.
def Json.Replace.toOption: (change: Json.Replace a) → Option (Option a)
  | Json.Replace.LeftOut => None
  | Json.Replace.Value value => Some (Some value)

--| The change with this [`Json.Replace.toOption`], or why `null` is none.
def Json.Replace.ofOption: (option: Option (Option a)) → Result (Json.Replace a) Text
  | None => Ok Json.Replace.LeftOut
  | Some None => Err "null isn't a value here: leave the key out to change nothing"
  | Some (Some value) => Ok (Json.Replace.Value value)

--| A field of this type is no key or the value's JSON; `null` is refused.
instance Json.Replace.instJsonCodec [auto codec: Json.Codec a]: Json.Codec (Json.Replace a) :=
  let options: Json.Codec (Json.Replace a) := Json.Codec.via Json.Replace.toOption Json.Replace.ofOption
  { described = { options.described | shape = SOption (SNotNull (SOption codec.described.shape)) } }

--| A codec by hand has no bare reference for a shape if the one it is made
--| from has none.
theorem Json.byHandWhole ∀ (shape: Described.Shape)
    (whole: Json.isRef shape = False):
    Json.isRef (Json.byHand shape) = False :=
  match free: Json.holdsFree shape with
    | True => byComputing
    | False => whole

--| Data fits the shape of a codec by hand if it fits the one's it is made
--| from.
theorem Json.byHandFits ∀ (scope: Described.Scope) (shape: Described.Shape)
    (data: Described.Data) (fits: Json.fits scope shape data):
    Json.fits scope (Json.byHand shape) data :=
  match free: Json.holdsFree shape with
    | True => fits
    | False => fits

--| A codec made from a faithful one by [`Json.Codec.via`] is faithful if
--| `from` takes back what `to` gives.
theorem Json.faithfulVia ∀ [a b: Type] [auto inner: Json.Codec b] (to: a → b) (from: b → Result a Text)
    (faithful: Json.Faithful b inner)
    (back: ∀ (x: a) => from (to x) = Ok x):
    Json.Faithful a (Json.Codec.via to from) :=
  {
    whole = Json.byHandWhole inner.described.shape faithful.whole,
    fits = (scope x =>
      Json.byHandFits scope inner.described.shape (inner.described.toData (to x)) (faithful.fits scope (to x))),
    back = (x => rewrite faithful.back (to x), back x)
  }

--| [`Json.faithfulVia`] for [`Json.Codec.viaExplained`].
theorem Json.faithfulViaExplained ∀ [a b: Type] [auto inner: Json.Codec b] (to: a → b) (from: b → Result a Json.Error)
    (faithful: Json.Faithful b inner)
    (back: ∀ (x: a) => from (to x) = Ok x):
    Json.Faithful a (Json.Codec.viaExplained to from) :=
  {
    whole = Json.byHandWhole inner.described.shape faithful.whole,
    fits = (scope x =>
      Json.byHandFits scope inner.described.shape (inner.described.toData (to x)) (faithful.fits scope (to x))),
    back = (x => rewrite faithful.back (to x), back x)
  }

--| A patch of a faithful codec's values is read back.
theorem Json.faithfulPatch ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.Faithful a codec):
    Json.Faithful (Json.Patch a) Json.Patch.instJsonCodec :=
  let options := Json.faithfulOption (Json.faithfulOption item)
  {
    whole = byComputing,
    fits = (scope patch => options.fits scope patch.toOption),
    back = (match
      | LeftOut | Null => byComputing
      | Value x => rewrite item.back x)
  }

--| A change of a faithful codec's values is read back.
theorem Json.faithfulReplace ∀ [a: Type] [auto codec: Json.Codec a]
    (item: Json.Faithful a codec):
    Json.Faithful (Json.Replace a) Json.Replace.instJsonCodec :=
  {
    whole = byComputing,
    fits = (scope change =>
      match change with
        | Json.Replace.LeftOut => byComputing
        | Json.Replace.Value x =>
          Json.fitsSome scope codec.described.shape (codec.described.toData x) item.whole (item.fits scope x)),
    back = (match
      | Json.Replace.LeftOut => byComputing
      | Json.Replace.Value x => rewrite item.back x)
  }
