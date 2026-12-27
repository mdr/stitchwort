-- expect-error: E-TYPE-MISMATCH
-- The program asks whether the shelf is full, and then how much room it has. The
-- proof matches on whether it is locked, which the program never asks, and inside
-- that, rightly, on the room. The goal is as it was in the outer `match`'s arms, so
-- the inner one isn't found there either. The error is at the outer one, with no
-- warning at the inner, which isn't the mistake (SW-8884).
import Std (Bool, List, Nat, Result)

type Shelf = { boxes: List Nat, most: Nat }

ability Store where
  look: () → {Store} Shelf
  put: Nat → {Store} ()

--| How a program ends: with a shelf, or without one.
type End = | Left (shelf: Shelf) | Gone

def onShelf (prog: () → {Store} a) (start: Shelf): End :=
  let go: Shelf → End :=
    handle prog() with
      | return _ => shelf => Left shelf
      | Store.look _, resume => shelf => resume shelf shelf
      | Store.put box, resume => shelf => resume () { shelf | boxes = [box, ..shelf.boxes] }
  go start

def Keeps (rule: Shelf → Prop) (end: End): Prop := match end with
  | Left shelf => rule shelf
  | Gone => False = True

def isFull (shelf: Shelf): Bool := shelf.boxes.length == shelf.most
def isLocked (shelf: Shelf) (box: Nat): Bool := shelf.most == box

--| How much room there is, or else how many boxes.
def room (shelf: Shelf): Result Nat Nat :=
  let count := shelf.boxes.length
  if count < shelf.most then Ok (shelf.most - count) else Err count

def limit (shelf: Shelf): Result Nat Nat := if shelf.most > 0 then Ok shelf.most else Err 1

def add: {Store} () := match isFull (Store.look ()) with
  | True => ()
  | False =>
    match room (Store.look ()) with
      | Ok left => Store.put left
      | Err count => Store.put count

theorem addKeeps ∀ (rule: Shelf → Prop) (shelf: Shelf) (box: Nat)
    (before: rule shelf) (goesOn: ∀ (box: Nat) => rule { shelf | boxes = [box, ..shelf.boxes] }):
    Keeps rule (onShelf (() => add) shelf) :=
  match isLocked shelf box with
    | True => before
    | False =>
      match room shelf with
        | Ok left => goesOn left
        | Err count => goesOn count

-- A warning stays where the outer `match` is on what the program asks, and the
-- inner one is on something else.
theorem addKeepsInside ∀ (rule: Shelf → Prop) (shelf: Shelf)
    (before: rule shelf) (goesOn: ∀ (box: Nat) => rule { shelf | boxes = [box, ..shelf.boxes] }):
    Keeps rule (onShelf (() => add) shelf) :=
  match isFull shelf with
    | True => before
    | False =>
      match limit shelf with
        | Ok most => goesOn most
        | Err least => goesOn least
