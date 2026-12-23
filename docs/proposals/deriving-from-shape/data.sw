-- Experiment for deriving-from-shape.md, the recommended mix: the compiler
-- derives, for each type, a conversion to and from one universal first-order
-- value (`Data`) and a description (`Shape`); a JSON library is ordinary
-- functions over those. Unlike codes.sw, this reaches recursive types.
namespace Described

import Std (IO, List, Nat, Option, Text)

type Json =
  | JNull
  | JBool (bool: Bool)
  | JNumber (number: Nat)
  | JText (text: Text)
  | JList (items: List Json)
  | JObject (fields: List (Text, Json))

--| Any value of any described type: which constructor, and its fields in
--| the order they were declared.
type Data =
  | DNat (number: Nat)
  | DText (text: Text)
  | DList (items: List Data)
  | DCase (index: Nat) (fields: List Data)

--| What `Data` of a type looks like, with the names a format needs.
type Shape =
  | SNat
  | SText
  | SList (item: Shape)
  | SUnion (alts: List Alt)
  | SSelf

type Alt = { tag: Text, fields: List Field }

type Field = { name: Text, shape: Shape }

--| `SSelf` stands for the whole type's shape.
def Shape.under (shape whole: Shape): Shape := match shape with
  | SSelf => whole
  | other => other

-- The library: Data to JSON, by recursion on the data

def Json.ofData (whole: Shape): Shape → Data → Json
  | SNat, DNat n => JNumber n
  | SText, DText t => JText t
  | SList item, DList items => JList (Json.ofItems whole (item.under whole) items)
  | SUnion alts, DCase index values =>
    match alts.get index with
      | Some alt => JObject [("tag", JText alt.tag), ..Json.ofFields whole alt.fields values]
      | None => JNull
  | _, _ => JNull

def Json.ofItems (whole item: Shape): List Data → List Json
  | [] => []
  | [value, ..rest] => [Json.ofData whole item value, ..Json.ofItems whole item rest]

def Json.ofFields (whole: Shape): List Field → List Data → List (Text, Json)
  | [field, ..fields], [value, ..rest] =>
    [(field.name, Json.ofData whole (field.shape.under whole) value), ..Json.ofFields whole fields rest]
  | _, _ => []

-- JSON to Data, by recursion on the JSON: each entry of an object is decoded
-- where it stands, then the fields are put in declared order.

def Alt.named (tag: Text): List Alt → Nat → Option (Nat, Alt)
  | [], _ => None
  | [alt, ..rest], index => if alt.tag = tag then Some (index, alt) else Alt.named tag rest (index + 1)

def Field.named (name: Text): List Field → Option Field
  | [] => None
  | [field, ..rest] => if field.name = name then Some field else Field.named name rest

def Data.named (name: Text): List (Text, Data) → Option Data
  | [] => None
  | [(key, value), ..rest] => if key = name then Some value else Data.named name rest

def Json.tagOf: List (Text, Json) → Option Text
  | [] => None
  | [("tag", JText tag), .._] => Some tag
  | [_, ..rest] => Json.tagOf rest

def Data.inOrder (path: Text) (found: List (Text, Data)): List Field → Result (List Data) Text
  | [] => Ok []
  | [field, ..rest] =>
    match Data.named field.name found with
      | None => Err "${path}: missing field '${field.name}'"
      | Some value =>
        match Data.inOrder path found rest with
          | Err why => Err why
          | Ok values => Ok [value, ..values]

@[noReceiver]
def Json.toData (whole: Shape) (path: Text): Shape → Json → Result Data Text
  | SNat, JNumber n => Ok (DNat n)
  | SNat, _ => Err "${path}: expected a number"
  | SText, JText t => Ok (DText t)
  | SText, _ => Err "${path}: expected text"
  | SList item, JList items =>
    match Json.toItems whole path 0 (item.under whole) items with
      | Err why => Err why
      | Ok values => Ok (DList values)
  | SList _, _ => Err "${path}: expected a list"
  | SUnion alts, JObject entries =>
    match Json.tagOf entries with
      | None => Err "${path}.tag: expected a tag"
      | Some tag =>
        match Alt.named tag alts 0 with
          | None => Err "${path}.tag: no case '${tag}'"
          | Some (index, alt) =>
            match Json.toFields whole path alt.fields entries with
              | Err why => Err why
              | Ok found =>
                match Data.inOrder path found alt.fields with
                  | Err why => Err why
                  | Ok values => Ok (DCase index values)
  | SUnion _, _ => Err "${path}: expected an object"
  | SSelf, _ => Err "${path}: a shape that refers to itself where nothing encloses it"

def Json.toItems (whole: Shape) (path: Text) (index: Nat) (item: Shape): List Json → Result (List Data) Text
  | [] => Ok []
  | [json, ..rest] =>
    match Json.toData whole "${path}[${index}]" item json with
      | Err why => Err why
      | Ok value =>
        match Json.toItems whole path (index + 1) item rest with
          | Err why => Err why
          | Ok values => Ok [value, ..values]

def Json.toFields (whole: Shape) (path: Text) (fields: List Field): List (Text, Json) → Result (List (Text, Data)) Text
  | [] => Ok []
  | [(key, json), ..rest] =>
    match Field.named key fields with
      | None => Json.toFields whole path fields rest
      | Some field =>
        match Json.toData whole "${path}.${key}" (field.shape.under whole) json with
          | Err why => Err why
          | Ok value =>
            match Json.toFields whole path fields rest with
              | Err why => Err why
              | Ok found => Ok [(key, value), ..found]

-- What the compiler would derive for a recursive, nested type

type Tree = | Leaf (weight: Nat) | Node (label: Text) (children: List Tree)

def Tree.shape: Shape := SUnion [
  { tag = "Leaf", fields = [{ name = "weight", shape = SNat }] },
  { tag = "Node", fields = [{ name = "label", shape = SText }, { name = "children", shape = SList SSelf }] }
]

def Tree.toData: Tree → Data
  | Leaf weight => DCase 0 [DNat weight]
  | Node label children => DCase 1 [DText label, DList (Tree.allToData children)]

def Tree.allToData: List Tree → List Data
  | [] => []
  | [tree, ..rest] => [Tree.toData tree, ..Tree.allToData rest]

def Tree.fromData: Data → Option Tree
  | DCase 0 [DNat weight] => Some (Leaf weight)
  | DCase 1 [DText label, DList items] => (Tree.allFromData items).map (Node label)
  | _ => None

def Tree.allFromData: List Data → Option (List Tree)
  | [] => Some []
  | [item, ..rest] =>
    match Tree.fromData item with
      | None => None
      | Some tree => (Tree.allFromData rest).map (trees => [tree, ..trees])

theorem Tree.thereAndBack ∀ (tree: Tree): Tree.fromData (Tree.toData tree) = Some tree := match tree with
  | Leaf weight => byComputing
  | Node label children => rewrite Tree.allThereAndBack children

theorem Tree.allThereAndBack ∀ (trees: List Tree): Tree.allFromData (Tree.allToData trees) = Some trees :=
  match trees with
    | [] => byComputing
    | [tree, ..rest] => rewrite Tree.thereAndBack tree, Tree.allThereAndBack rest

def Tree.toJson (tree: Tree): Json := Json.ofData Tree.shape Tree.shape tree.toData

def Tree.fromJson (json: Json): Result Tree Text := match Json.toData Tree.shape "$" Tree.shape json with
  | Err why => Err why
  | Ok value => (Tree.fromData value).toResult "$: not a Tree"

def oak: Tree := Node "oak" [Leaf 3, Node "bough" [Leaf 1, Leaf 2]]

test "a tree, out and back" := Tree.fromJson oak.toJson == Ok oak

test "a wrong leaf, deep down, says where" :=
  Tree.fromJson
    (JObject [
      ("tag", JText "Node"),
      ("label", JText "oak"),
      ("children", JList [JObject [("tag", JText "Leaf"), ("weight", JText "heavy")]])
    ])
    == Err "$.children[0].weight: expected a number"

def main(): {IO} () := IO.print "${Tree.fromJson oak.toJson}"
