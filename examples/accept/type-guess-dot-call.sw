-- A data type and a definition that only a guess at a dot call joins aren't
-- one cycle: `box.size`, with `box` bound by a list pattern or a lambda, may
-- mean `Crate.size` until types are known, but means `Box.size` (SW-8987).
import Std (List)

type Box = { width: Nat }

def Box.size (box: Box): Nat := box.width

-- The guess is in a definition the type uses.
def total: List Box → Nat
  | [] => 0
  | [box, ..rest] => box.size + total rest

type Crate = { boxes: List Box, light: total boxes ≤ 10 }

def Crate.size (crate: Crate): Nat := total crate.boxes

test "a crate" := Crate.size { boxes = [{ width = 3 }, { width = 4 }], light = byComputing } == 7

-- The guess is in the type.
type Shelf = { boxes: List Box, narrow: List.All (box => box.size ≤ 10) boxes }

def Shelf.size (shelf: Shelf): Nat := shelf.boxes.length

theorem Shelf.sizeIsLength ∀ (shelf: Shelf): shelf.size = shelf.boxes.length := byComputing

-- Two types that need each other, and a definition of each.
type Tree =
  | Node (children: List Branch) (boxes: List Box) (narrow: List.All (box => box.size ≤ 10) boxes)
type Branch = | Twig (tree: Tree)

def Tree.size: Tree → Nat
  | Node children _ _ => children.length

def Branch.size: Branch → Nat
  | Twig tree => tree.size
