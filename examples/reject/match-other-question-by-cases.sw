-- expect-error: E-TYPE-MISMATCH
-- As in match-other-question.sw, the `match` is on what only `goesOn` has. Its
-- arms leave the program's own question to `cases`, which decides it by itself,
-- so where that fails nothing is said at the `match` (SW-8872).
import Std (Bool, List, Nat)

type Shelf = { boxes: List Nat, most: Nat, locked: Bool }

ability Store where
  look: () → {Store} Shelf
  put: Nat → {Store} ()

def onShelf (prog: () → {Store} a) (start: Shelf): (Shelf, a) :=
  let go: Shelf → (Shelf, a) :=
    handle prog() with
      | return result => shelf => (shelf, result)
      | Store.look _, resume => shelf => resume shelf shelf
      | Store.put box, resume => shelf => resume () { shelf | boxes = [box, ..shelf.boxes] }
  go start

def isFull (shelf: Shelf): Bool := shelf.boxes.length == shelf.most
def isLocked (shelf: Shelf): Bool := shelf.locked || shelf.most == 0

def add (box: Nat): {Store} Bool :=
  if isFull (Store.look ()) then False
  else
    Store.put box
    True

theorem addKeepsByCases ∀ (rule: Shelf → Prop) (shelf: Shelf) (box: Nat)
    (before: rule shelf) (goesOn: isLocked shelf = False → rule { shelf | boxes = [box, ..shelf.boxes] }):
    rule (onShelf (() => add box) shelf).fst :=
  match locked: isLocked shelf with
    | True => cases then before
    | False => cases then goesOn locked
