-- expect-warning: L-MARK-UNUSED
-- `@[json.digits]` and `@[json.text]` say how the numbers of a field are
-- written. On a field that holds the marked type itself, or a marked type
-- that holds it in turn, they change nothing: that type's own fields say how
-- their numbers are written. `@[json.as …]` and `@[json.either]` change
-- nothing where a `Json.Codec` by hand doesn't ask how what its type holds is
-- written. The lint `mark-unused` (a hint) says so.
import Std (Instant, Json, List, Nat, Option, Result, SafeNat, Text)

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

-- Fires before a `new` type, whose value's numbers are a tin's.
@[json, json.digits]
type Tins = new List Tin

@[json]
type Tin = { @[json.text] grams: Nat, inside: Option Tins }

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

-- Its codec by hand writes the label alone, whatever the value is.
type Labelled (a: Type) = { value: a, label: Text }

instance Labelled.json: Json.Codec (Labelled a) := Json.Codec.via (.label) (_ => Err "only written")

-- Fires on both.
@[json]
type Parcel = {
  @[json.as Json.seconds] sent: List (Labelled Instant),
  @[json.either] grams: Labelled SafeNat
}

test "the marks on a parcel's fields change nothing" :=
  Json.encodeText ({ sent = [], grams = { value = 3, label = "three" } }: Parcel) == "{\"sent\":[],\"grams\":\"three\"}"

-- Not: this one asks for a codec of what it holds.
type Boxed (a: Type) = { value: a }

instance Boxed.json [auto codec: Json.Codec a]: Json.Codec (Boxed a) :=
  Json.Codec.via (.value) (value => Ok ({ value }: Boxed a))

@[json]
type Crate = {
  @[json.as Json.seconds] packed: Boxed Instant,
  @[json.either] grams: List (Boxed SafeNat)
}

test "the marks on a crate's fields do" :=
  Json.encodeText ({ packed = { value = Instant.ofMillis 3000 }, grams = [{ value = 4 }] }: Crate)
    == "{\"packed\":3,\"grams\":[4]}"
