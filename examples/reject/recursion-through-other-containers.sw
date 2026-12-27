-- expect-error: E-TERMINATION
-- A function given to `map` calls the one being defined on what an array, a
-- list of pairs or an optional list in the value holds, or a list in a type
-- with a field called `size`, which so has no generated size. Each message
-- has the program that checks
-- (examples/accept/recursion-through-other-containers.sw).
import Std (Array, List, Nat, Option, Text)

type Node = { value: Nat, kids: Array Node }

def Node.total (node: Node): Nat := node.value + (node.kids.map (.total)).sum

def Node.weighted (node: Node) (depth: Nat): Nat :=
  node.value * depth + (node.kids.toList.map (part => Node.weighted part (depth + 1))).sum

type Json = | Number (value: Nat) | Object (fields: List (Text, Json))

def Json.tally: Json → Nat
  | Number value => value
  | Object fields => (fields.map ((_, part) => part.tally)).sum

def Json.deep (json: Json) (depth: Nat): Nat := match json with
  | Number value => value * depth
  | Object fields => (fields.map (field => Json.deep field.snd (depth + 1))).sum

type Page = { value: Nat, parts: Option (List Page) }

def Page.count (page: Page): Nat := page.value + (page.parts.getOr [] |> .map (.count)).sum

type File = { size: Nat, files: List File }

def File.bytes (file: File): Nat := file.size + (file.files.map (.bytes)).sum

type Folder = { size: Nat, folders: Array Folder }

def Folder.weight (folder: Folder): Nat := folder.size + (folder.folders.map (.weight)).sum

type Menu = { size: Nat, items: Option (List Menu) }

def Menu.price (menu: Menu) (extra: Nat): Nat :=
  menu.size + (menu.items.getOr [] |> .map (item => Menu.price item extra)).sum
