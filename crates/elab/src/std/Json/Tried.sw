import Json.Tried (Good, Bad)

--| `Json.Tried`: a value that may not read, without the list it is in being
--| lost for it. A list of a type refuses the whole list for one item that
--| isn't of the type; a list of `Json.Tried` of it has every item, each
--| either `Good` or `Bad`:
--|
--| ```stitchwort
--|   import Std (Json, List, SafeNat, Text)
--|
--|   @[json]
--|   type Ticket = { id: SafeNat, summary: Text }
--|
--|   @[json]
--|   type Page = { issues: List (Json.Tried Ticket) }
--|
--|   test "the second has no summary" :=
--|     let text := "{\"issues\":[{\"id\":1,\"summary\":\"a\"},{\"id\":2},{\"id\":3,\"summary\":\"c\"}]}"
--|     match (Json.decodeText text: Result Page Json.Error) with
--|       | Err _ => False
--|       | Ok page =>
--|         let { good, bad } := Json.sift page.issues
--|         good.map (.summary) == ["a", "c"] ∧ bad.map (.describe) == ["[1]: missing field \"summary\""]
--| ```
--|
--| The program chooses it, field by field, and can't forget that it did:
--| there is no ticket to be had but by a `match` or by [`Json.sift`], which
--| gives the bad ones too. For a page of an API that is a bare list, the
--| page is a `List (Json.Tried Issue)`.
--|
--| To its description it is any JSON at all, so an OpenAPI document says
--| nothing of the item, and [`Json.unread`] doesn't look inside: it says
--| `issues[] (read by hand)`. To ask it of the items too, give the page its
--| item's type as a parameter, and ask it of the page of plain items:
--|
--| ```stitchwort
--|   import Std (Json, List, Option, Text)
--|
--|   @[json]
--|   type Step = { name: Text, note: Option Text }
--|
--|   @[json]
--|   type Listing (item: Type) = { steps: List item }
--|
--|   --| What the program reads.
--|   type Steps = Listing (Json.Tried Step)
--|
--|   test "a misspelt name shows, also inside the items" :=
--|     let shown := "{\"steps\":[{\"name\":\"a\",\"notes\":\"b\"}]}"
--|     Json.unread (Listing Step) shown == Ok ["steps[].notes"]
--|       ∧ Json.unread Steps shown == Ok ["steps[] (read by hand)"]
--| ```

--| A value that was read (`Good`), or the JSON that couldn't be, with the
--| reason (`Bad`). `Bad` prints with [`Json.Error.shown`], so nothing of the
--| JSON is in a log.
type Json.Tried (a: Type) =
  | Good (value: a)
  | Bad (json: Json) (error: Json.Error)

--| Reads any JSON: `Good` if it is an `a`, and `Bad` if it isn't. A `Bad` is
--| written as the JSON that it was.
instance Json.Tried.instJsonCodec [auto codec: Json.Codec a]: Json.Codec (Json.Tried a) :=
  Json.Codec.via
    (match
      | Good value => Json.encode value
      | Bad json _ => json)
    (json =>
      match (Json.decode json: Result a Json.Error) with
        | Ok value => Ok (Good value)
        | Err error => Ok (Bad json error))

--| The value, or `Bad` with the reason and nothing of the JSON.
instance Json.Tried.instShow [auto shows: Show a]: Show (Json.Tried a) :=
  Show.fromText (match
    | Good value => "Good (${value})"
    | Bad _ error => "Bad (${error.shown})")

--| The value, if it was read.
def Json.Tried.toOption: (tried: Json.Tried a) → Option a := match some | Good value => value

--| An item that couldn't be read: its place in the list, counted from 0 as
--| in a JSON error's path, the JSON that was there, and why. It prints as
--| [`Json.BadItem.describe`].
type Json.BadItem = { place: Nat, json: Json, error: Json.Error }

--| Which item, and why, for a log: `[3].fields: missing field "summary"`,
--| with nothing of the JSON in it ([`Json.Error.shown`]).
-- The step in front, so that a deeper path goes on from it: `[3].fields`.
def Json.BadItem.describe (item: Json.BadItem): Text := (item.error.under (Json.Step.AtIndex item.place)).shown

--| As [`Json.BadItem.describe`] writes it.
instance Json.BadItem.instShow: Show Json.BadItem := Show.fromText Json.BadItem.describe

--| The items of a list that were read, in order, and those that weren't.
type Json.Sifted (a: Type) = { good: List a, bad: List Json.BadItem }

--| [`Json.sift`] of a list whose first item is at `place`.
def Json.siftFrom (place: Nat): (items: List (Json.Tried a)) → Json.Sifted a
  | [] => { good = [], bad = [] }
  | [Good value, ..rest] =>
    let { good, bad } := Json.siftFrom (place + 1) rest
    { good = [value, ..good], bad }
  | [Bad json error, ..rest] =>
    let { good, bad } := Json.siftFrom (place + 1) rest
    { good, bad = [{ place, json, error }, ..bad] }

--| The good items of a list and the bad ones, each of these with its place.
--| Of a list that came in pages the places go on from one page to the next.
def Json.sift (items: List (Json.Tried a)): Json.Sifted a := Json.siftFrom 0 items

--| No item is lost: each is among the good or the bad.
theorem Json.siftLengthFrom ∀ (place: Nat) (items: List (Json.Tried a)):
    (Json.siftFrom place items).good.length + (Json.siftFrom place items).bad.length = items.length :=
  match items with
    | [] => byComputing
    | [Good _, ..rest] | [Bad _ _, ..rest] => arithmetic [Json.siftLengthFrom (place + 1) rest]

--| [`Json.siftLengthFrom`] of the whole list.
theorem Json.siftLength ∀ (items: List (Json.Tried a)):
    (Json.sift items).good.length + (Json.sift items).bad.length = items.length :=
  Json.siftLengthFrom 0 items

@[json]
type Json.Tests.Tried.Ticket = { id: SafeNat, summary: Text }

@[json]
type Json.Tests.Tried.Page = {
  issues: List (Json.Tried Json.Tests.Tried.Ticket)
}

test "Json.Tried: the good items, and where and why the others didn't read, with nothing of theirs in the words" :=
  let text :=
    "{\"issues\":[{\"id\":1,\"summary\":\"a\"},{\"id\":2},{\"id\":\"s3cret\",\"summary\":\"c\"},null,{\"id\":4,\"summary\":\"d\"}]}"
  match (Json.decodeText text: Result Json.Tests.Tried.Page Json.Error) with
    | Err _ => False
    | Ok page =>
      let { good, bad } := Json.sift page.issues
      good.map (.summary) == ["a", "d"]
        ∧ bad.map (.describe)
          == ["[1]: missing field \"summary\"", "[2].id: expected a whole number, found \"***\"",
            "[3]: expected an object, found null"]
        ∧ Json.encodeText page == text
        ∧ ¬"${page.issues}".contains "s3cret"
