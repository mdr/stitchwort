-- What to write in place of two fields that `@[json]` refuses: a type that
-- holds itself in a pair (`List (Text, Folder)`), and data whose type depends
-- on another field (`slot: Fin size.value`).
import Std (Json, List, Result, SafeNat, Text)

-- A record of one's own holds the type in turn, with names a reader can use.
@[json]
type Folder = { name: Text, inside: List Entry }

@[json]
type Entry = { label: Text, folder: Folder }

def sample: Folder := { name = "top", inside = [{ label = "a", folder = { name = "in", inside = [] } }] }

test "a folder's JSON" :=
  Json.encodeText sample
    == "{\"name\":\"top\",\"inside\":[{\"label\":\"a\",\"folder\":{\"name\":\"in\",\"inside\":[]}}]}"

test "is read back" := Json.decodeText (Json.encodeText sample) == Ok sample

test "and its outline ends" := Json.outline Folder == "Folder = {name: Text, inside: [{label: Text, folder: Folder}]}"

-- A type that stands alone, with the limit in a proof field, which reading
-- checks.
@[json]
type Shelf = { size: SafeNat, slot: SafeNat, fits: slot.value < size.value }

test "a slot on the shelf is read" :=
  (Json.decodeText "{\"size\":3,\"slot\":2}": Result Shelf Json.Error).map (.slot) == Ok 2

test "one past its end is refused" := (Json.decodeText "{\"size\":3,\"slot\":3}": Result Shelf Json.Error).isErr
