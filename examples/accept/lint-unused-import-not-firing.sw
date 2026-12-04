-- Every name these imports list is used, each in another way: written on its
-- own, in a signature, as a qualifier, through a constructor in a pattern or
-- an expression, through an ability's operation, and under a new name. An
-- `import N (..)` is left alone.
import Std (List, Nat, Option, Ordering, Exists, State, Show, Eq)
import Std.List (length as count)
import Std.Map (..)

type Pt = { x: Nat, y: Nat }

instance Pt.instShow: Show Pt := Show.fromText (p => "(${p.x}, ${p.y})")

--| The size of `xs`.
def size (xs: List Nat): Nat := count xs

def firstOr (o: Option Nat): Nat := match o with
  | Some n => n
  | None => 0

def below (n: Nat): Nat := match Nat.compare n 3 with
  | Less => 1
  | _ => 0

theorem one: ∃ (n: Nat) => n = 1 := Witness 1 byComputing

def next: {State Nat} Nat := get ()

def flip (h: 1 = 2): 2 = 1 := Eq.flipped h
