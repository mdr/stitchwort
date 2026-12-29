-- expect-error: E-UNKNOWN-NAME
-- A function in a type's index that nothing declares is unknown, unless the
-- signature says what it takes and gives: then it is a parameter (SW-9100).
import Std (Nat, Vec)

def double (n: Nat): Nat := n + n

def first (xs: Vec a (dubble n)): Nat := 0

def three (xs: Vec Nat (dubble 3)): Nat := 0

def arrows (x: a): Vec a (dubble n) → Nat
  | _ => 1

-- Nothing is spelt like it.
def anything (xs: Vec Nat (transform 3 4)): Vec Nat (transform 3 4) := xs

def inside (n: Nat): Nat :=
  def size (xs: Vec Nat (dubble 3)): Nat := 0
  n

-- In a constructor of a type with indices.
type Tree: Nat → Type = | Leaf: Tree 0 | Fork (left: Tree (dubble 1)): Tree 1

-- Its type is known: `[f: Nat → Nat]`, bound automatically.
def known (n: Nat) (xs: Vec a (f n)): Vec a (f n) := xs
