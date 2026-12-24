-- A generic marked type whose default names no type, in a field that holds
-- the type itself or another of its group (SW-7932).

import Std (Json, List, Option, Result, SafeNat, Text)

@[json]
type Folder (a: Type) = {
  label: a,
  inside: List (Folder a) := [],
  beside: Option (Folder a) := None
}

test "missing keys mean the defaults" :=
  Json.decodeText "{\"label\":1}" == Ok ({ label = 1, inside = [], beside = None }: Folder SafeNat)

@[json]
type Tree (a: Type) = | Leaf | Node (value: a) (children: Forest a)

@[json]
type Forest (a: Type) = { trees: List (Tree a) := [] }

test "in a group" := (Json.decodeText "{}": Result (Forest Text) Json.Error) == Ok { trees = [] }

test "both ways" := Json.decodeText (Json.encodeText (Node "a" { trees = [Leaf] })) == Ok (Node "a" { trees = [Leaf] })
