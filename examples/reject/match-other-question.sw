-- expect-error: E-TYPE-MISMATCH
-- The program asks whether the shelf is full, and its proof matches on
-- whether it is locked, which `goesOn` is about. The `match` finds that in
-- `goesOn`, so it isn't warned about, and the program's own question stays
-- undecided in both arms. The error says at the `match` what the program asks
-- (SW-8872). The ability is the program's own.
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

theorem addKeeps ∀ (rule: Shelf → Prop) (shelf: Shelf) (box: Nat)
    (before: rule shelf) (goesOn: isLocked shelf = False → rule { shelf | boxes = [box, ..shelf.boxes] }):
    rule (onShelf (() => add box) shelf).fst :=
  match locked: isLocked shelf with
    | True => before
    | False => goesOn locked

-- Nothing is said where a `match` in the arm is on what the program asks.
theorem addKeepsInside ∀ (rule: Shelf → Prop) (shelf: Shelf) (box: Nat)
    (before: rule shelf) (goesOn: isLocked shelf = False → rule { shelf | boxes = [box, ..shelf.boxes] }):
    rule (onShelf (() => add box) shelf).fst :=
  match locked: isLocked shelf with
    | True =>
      match full: isFull shelf with
        | True => before
        | False => before
    | False =>
      match full: isFull shelf with
        | True => before
        | False => goesOn locked
