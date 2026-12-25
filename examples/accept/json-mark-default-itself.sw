-- A field's default is what a missing key means, also where the field's
-- codec writes it as it writes another value and gives the other one back.
import Std.Json (JNull)
import Std (Json, List, Option, Result, SafeNat, Text)

-- `Keep` and `Clear` are both written as `null`, which is read as `Clear`.
type Change (a: Type) = | Keep | Clear | Set (value: a)

def Change.toOption: Change a → Option a := match some | Set value => value

def Change.of: Option a → Change a
  | None => Clear
  | Some value => Set value

instance Change.json [auto inner: Json.Codec a]: Json.Codec (Change a) :=
  Json.Codec.via Change.toOption (value => Ok (Change.of value))

@[json]
type Patch = {
  version: SafeNat,
  note: Change Text := Keep,
  email: Change Text := Set "none",
  count: SafeNat := 3
}

def read (text: Text): Result Patch Json.Error := Json.decodeText text

test "a key left out is the default" := read "{\"version\":1}" == Ok { version = 1, note = Keep, email = Set "none" }

test "null is what the codec reads" :=
  read "{\"version\":1,\"note\":null,\"email\":null}" == Ok { version = 1, note = Clear, email = Clear }

test "a value is itself, beside a key left out" :=
  read "{\"version\":1,\"note\":\"x\",\"count\":4}" == Ok { version = 1, note = Set "x", count = 4 }

test "what is wrong is still said, beside a key left out" :=
  (read "{\"version\":1,\"email\":3}").mapError .message == Err "email: expected text, found 3"
    ∧ (read "{\"note\":\"x\"}").mapError .message == Err "missing field \"version\""

-- A codec that reads any JSON, so that no data tells it a key was left out.
type Loose = | Kept | Read (json: Json)

instance Loose.json: Json.Codec Loose :=
  Json.Codec.via
    (match
      | Read json => json
      | Kept => JNull)
    (json => Ok (Read json))

-- Inside another type, in a constructor, and beside a proof.
@[json]
type Step =
  | Wait
  | Send { loose: Loose := Kept, size: SafeNat, some: 0 < size.value, patches: List Patch := [] }

test "in a constructor" :=
  (Json.decodeText "[{\"tag\":\"Wait\"},{\"tag\":\"Send\",\"size\":2,\"patches\":[{\"version\":1}]}]": Result
    (List Step)
    Json.Error)
    == Ok [Wait, Send { size = 2, some = byComputing, patches = [{ version = 1 }] }]

test "a proof is decided again beside a key left out" :=
  (Json.decodeText "{\"tag\":\"Send\",\"size\":0}": Result Step Json.Error).toOption == None

-- A type that holds itself, with a default that holds one of its own.
@[json]
type Tree =
  | Leaf { note: Change Text := Keep }
  | Node { trees: List Tree := [Leaf Keep], note: Change Text := Clear }

test "a default that holds the type itself" :=
  (Json.decodeText "[{\"tag\":\"Leaf\"},{\"tag\":\"Node\"},{\"tag\":\"Node\",\"trees\":[{\"tag\":\"Node\"}]}]": Result
    (List Tree)
    Json.Error)
    == Ok [Leaf Keep, Node [Leaf Keep] Clear, Node [Node [Leaf Keep] Clear] Clear]

-- A parameter's codec is known only where the type is used.
@[json]
type Box (a: Type) = { value: Change a := Keep, others: List a := [] }

test "a generic type" :=
  (Json.decodeText "{}": Result (Box SafeNat) Json.Error) == Ok { value = Keep, others = [] }
    ∧ (Json.decodeText "{\"value\":null}": Result (Box SafeNat) Json.Error) == Ok { value = Clear, others = [] }

-- A default that is read back stays in the shape as its data.
test "a default that is read back is its data" := match Json.shapeOf Patch with
  | Std.Described.Shape.SRecord _ [_, note, _, count] =>
    note.default == Some (Std.Described.leftOut (Json.dataOf (Keep: Change Text)))
      ∧ count.default == Some (Json.dataOf (3: SafeNat))
  | _ => False
