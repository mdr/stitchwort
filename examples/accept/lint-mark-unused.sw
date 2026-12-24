-- expect-warning: L-MARK-UNUSED
-- `@[json.digits]` and `@[json.text]` say how the numbers of a field are
-- written. On a field that holds the marked type itself, or a marked type
-- that holds it in turn, they change nothing: that type's own fields say how
-- their numbers are written. The lint `mark-unused` (a hint) says so.
import Std (Json, List, Nat, Option, Text)

-- Fires on `inside`: the sizes there are written as `size` says.
@[json]
type Folder = { @[json.text] size: Nat, @[json.digits] inside: List Folder }

test "the mark on `inside` changes nothing" :=
  Json.encodeText ({ size = 1, inside = [{ size = 2, inside = [] }] }: Folder)
    == "{\"size\":\"1\",\"inside\":[{\"size\":\"2\",\"inside\":[]}]}"

-- Fires on `parts` and `whole`: types that hold each other.
@[json]
type Whole = {
  @[json.digits] parts: List Part,
  @[json.digits] weights: List Nat
}

@[json]
type Part =
  | Leaf (@[json.digits] weight: Nat)
  | Inner (@[json.text] whole: Option Whole)

-- Not: each number here is written as its field says, a type's parameter
-- given a number included.
@[json]
type Named (a: Type) = { name: Text, value: a, more: Option (Named a) }

@[json]
type Shelf = {
  @[json.digits] sizes: List Nat,
  @[json.text] top: Named Nat,
  @[json.digits] count: Nat
}

test "the marks on a shelf's fields do" :=
  Json.encodeText ({ sizes = [1], top = { name = "a", value = 2, more = None }, count = 3 }: Shelf)
    == "{\"sizes\":[1],\"top\":{\"name\":\"a\",\"value\":\"2\"},\"count\":3}"
