-- Marked types that hold each other: in either order, directly and in `List`
-- and `Option`, generic, with a `new` type among them, and three in a ring.

import Std (Json, List, Option, Result, SafeNat, Text)

@[json]
type Folder = { name: Text, files: List File }

@[json]
type File = { name: Text, archive: Option Folder }

def nested: Folder :=
  { name = "a", files = [{ name = "b", archive = None }, { name = "c", archive = Some { name = "d", files = [] } }] }

test "a folder" :=
  Json.encodeText nested
    == "{\"name\":\"a\",\"files\":[{\"name\":\"b\"},{\"name\":\"c\",\"archive\":{\"name\":\"d\",\"files\":[]}}]}"

test "a folder back" := Json.decodeText (Json.encodeText nested) == Ok nested

test "a file" :=
  Json.encodeText ({ name = "f", archive = Some nested }: File)
    == "{\"name\":\"f\",\"archive\":" ++ Json.encodeText nested ++ "}"

test "where a refusal is" :=
  (Json.decodeText "{\"name\":\"a\",\"files\":[{\"name\":\"b\",\"archive\":{\"name\":7,\"files\":[]}}]}": Result Folder
      Json.Error)
    == Err
      (Json.Error.Mismatch
        [Json.Step.AtKey "files", Json.Step.AtIndex 0, Json.Step.AtKey "archive", Json.Step.AtKey "name"]
        "expected text, found 7")

-- a tree whose branches are a type of their own, over any marked type

@[json]
type Tree (a: Type) = | Leaf | Node (value: a) (children: Forest a)

@[json]
type Forest (a: Type) = { trees: List (Tree a) }

def tree: Tree SafeNat := Node 1 { trees = [Leaf, Node 2 { trees = [] }] }

test "a tree" :=
  Json.encodeText tree
    == "{\"tag\":\"Node\",\"value\":1,\"children\":{\"trees\":[{\"tag\":\"Leaf\"},{\"tag\":\"Node\",\"value\":2,\"children\":{\"trees\":[]}}]}}"
test "a tree back" := Json.decodeText (Json.encodeText tree) == Ok tree
test "a forest back" := Json.decodeText (Json.encodeText ({ trees = [tree] }: Forest SafeNat)) == Ok { trees = [tree] }

-- three in a ring: a statement holds a block, which holds statements

@[json]
type Block = { note: Option Text, lines: Lines := Lines [] }

@[json]
type Lines = new List Statement

@[json, json.tag "do"]
type Statement =
  | Say (text: Text)
  | @[json.name "repeat"] Repeat (times: SafeNat) (some: 0 < times.value) (block: Block)
  | Choose (options: List (Option Lines))

def program: Block := {
  note = None,
  lines = Lines [Say "hi", Repeat 3 byComputing { note = Some "in", lines = Lines [] }, Choose [None, Some (Lines [])]]
}

test "a block" :=
  Json.encodeText program
    == "{\"lines\":[{\"do\":\"Say\",\"text\":\"hi\"},{\"do\":\"repeat\",\"times\":3,\"block\":{\"note\":\"in\",\"lines\":[]}},{\"do\":\"Choose\",\"options\":[null,[]]}]}"
test "a block back" := Json.decodeText (Json.encodeText program) == Ok program
test "a statement back" :=
  Json.decodeText (Json.encodeText (Repeat 1 byComputing program)) == Ok (Repeat 1 byComputing program)
test "lines back" := Json.decodeText (Json.encodeText program.lines) == Ok program.lines
test "the default" := Json.decodeText "{}" == Ok ({ note = None, lines = Lines [] }: Block)
test "a proof is checked again" :=
  (Json.decodeText "{\"lines\":[{\"do\":\"repeat\",\"times\":0,\"block\":{}}]}": Result Block Json.Error)
    == Err (Json.Error.Mismatch [Json.Step.AtKey "lines", Json.Step.AtIndex 0] "`Statement` needs 0 < times.value")
test "the outline" :=
  Json.outline Block
    == "Block = {note?: Text, lines?: [Statement = Say {text: Text} | repeat {times: SafeNat, block: Block} | Choose {options: [[Statement]?]}]}"
