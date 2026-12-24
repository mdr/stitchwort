-- What a field's type can't say about a record of its own group
-- (reject/group-field-read.sw) is stated once the group is finished: in a
-- type that holds the value beside the fact, or a proposition about it
-- (SW-7933).
import Std (List, Nat, Text, byDecision)
import Std.List (length)

type Menu = { title: Text, items: List Item }

-- A field's default is checked once the group is finished, so it may read
-- a field.
type Item = | Sub (menu: Menu) (width: Nat := menu.title.length) | Sep

type FullMenu = { menu: Menu, full: 0 < length menu.items }

def Item.Full (item: Item): Prop := match item with
  | Sub menu _ => 0 < length menu.items
  | Sep => 0 = 0

-- A record that mentions itself, with the fact about its own part outside.
type Tree = { label: Nat, kids: List Tree }

type Rooted = { tree: Tree, root: tree.label = 0 }

-- A field may mention an earlier field of the same value.
type Counted = { label: Nat, kids: List Counted, zero: label = 0 }

-- A `new` type of a group, read after it.
type Wrap = | Wrapped (inner: Box) | Bare

type Box = new (List Wrap)

type Emptied = { box: Box, empty: box.value = [] }

def separators: Menu := { title = "lines", items = [Sep, Sep] }

def full: FullMenu := { menu = separators, full = byDecision }

test "a full menu" := full.menu.items.length == 2
test "a default that reads a field" :=
  (match Sub separators with
    | Sub _ width => width
    | Sep => 0)
    == 5
test "a rooted tree" := ({ tree = { label = 0, kids = [] }, root = byComputing }: Rooted).tree.label == 0
