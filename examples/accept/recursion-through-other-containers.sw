-- What the notes of examples/reject/recursion-through-other-containers.sw say
-- to write. For an array or an optional list the size is the measure, with
-- `attach` on the list inside. For a list of pairs, and in a type with a field
-- called `size`, the list has a function of its own that takes it apart.
import Std (Array, List, Nat, Option, Text)

type Node = { value: Nat, kids: Array Node }

def Node.total (node: Node): Nat
    decreasing Node.size node
:=
  match node with | { kids, .. } => node.value + (kids.toList.attach.map (part => Node.total part.value)).sum

def Node.weighted (node: Node) (depth: Nat): Nat
    decreasing Node.size node
:=
  match node with
    | { kids, .. } => node.value * depth + (kids.toList.attach.map (part => Node.weighted part.value (depth + 1))).sum

theorem Node.totalExample: Node.total { value = 1, kids = [{ value = 2, kids = Array.empty }].toArray } = 3 :=
  byComputing

type Json = | Number (value: Nat) | Object (fields: List (Text, Json))

def Json.tally (json: Json): Nat := match json with
  | Number value => value
  | Object fields => Json.tallyOf fields

def Json.tallyOf (parts: List (Text, Json)): Nat := match parts with
  | [] => 0
  | [(_, part), ..rest] => Json.tally part + Json.tallyOf rest

def Json.deep (json: Json) (depth: Nat): Nat := match json with
  | Number value => value * depth
  | Object fields => Json.deepOf fields (depth + 1)

def Json.deepOf (parts: List (Text, Json)) (depth: Nat): Nat := match parts with
  | [] => 0
  | [(_, part), ..rest] => Json.deep part depth + Json.deepOf rest depth

theorem Json.tallyExample: Json.tally (Object [("a", Number 1), ("b", Object [("c", Number 2)])]) = 3 := byComputing

type Page = { value: Nat, parts: Option (List Page) }

def Page.count (page: Page): Nat
    decreasing Page.size page
:=
  match page with
    | { parts, .. } =>
      page.value
        + (match parts with
          | Some parts => (parts.attach.map (part => Page.count part.value)).sum
          | None => 0)

theorem Page.countExample: Page.count { value = 1, parts = Some [{ value = 2, parts = None }] } = 3 := byComputing

type File = { size: Nat, files: List File }

def File.bytes (file: File): Nat := match file with | { files, .. } => file.size + File.bytesOf files

def File.bytesOf (parts: List File): Nat := match parts with
  | [] => 0
  | [part, ..rest] => File.bytes part + File.bytesOf rest

type Folder = { size: Nat, folders: Array Folder }

def Folder.weight (folder: Folder): Nat := match folder with
  | { folders = { toList = parts }, .. } => folder.size + Folder.weightOf parts

def Folder.weightOf (parts: List Folder): Nat := match parts with
  | [] => 0
  | [part, ..rest] => Folder.weight part + Folder.weightOf rest

type Menu = { size: Nat, items: Option (List Menu) }

def Menu.price (menu: Menu) (extra: Nat): Nat := match menu with
  | { items, .. } =>
    menu.size
      + (match items with
        | Some parts => Menu.priceOf parts extra
        | None => extra)

def Menu.priceOf (parts: List Menu) (extra: Nat): Nat := match parts with
  | [] => 0
  | [part, ..rest] => Menu.price part extra + Menu.priceOf rest extra
