-- expect-error: E-TYPE-MISMATCH
-- `Shelf` is a list with a `find` of its own, which `.find` means on one: a
-- mismatch says so, and how to write the list's.
import Std (List, Nat, Option)

type Shelf = List Nat

def Shelf.find (shelf: Shelf) (wanted: Nat): Option Nat := List.find shelf (book => book == wanted)

def checked (shelf: Shelf): Option Nat := shelf.find (book => book == 3)

def inferred (shelf: Shelf): Nat :=
  let found := shelf.find (book => book == 3)
  0
