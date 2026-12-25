-- `cases` on a program that reads and writes can split on what it reads as the
-- program tests it, `shelf.at first`, without going inside: which way the
-- shelf is ordered, its boxes, a box's text. Inside, this proof runs into
-- cases that `added` can't close (SW-8396). The ability is the program's own:
-- nothing here is known to `cases` by name.
import Std (Bool, List, Nat, Option, Text)

type Box = { number: Nat, holds: Text, sealed: Bool }

type Shelf = { boxes: List Box, reversed: Bool, skipping: Option Nat }

ability Store where
  find: Nat → {Store} Option Box
  put: Box → {Store} Bool

def Shelf.ordered (shelf: Shelf): List Box :=
  let kept := match shelf.skipping with
    | None => shelf.boxes
    | Some count => shelf.boxes.drop count
  if shelf.reversed then kept.reverse else kept

def Shelf.at (shelf: Shelf) (number: Nat): Option Box := (shelf.ordered.filter (.number == number)).head

def Shelf.has (shelf: Shelf) (number: Nat): Bool := shelf.ordered.any (.number == number)

def onShelf (prog: () → {Store} a) (start: Shelf): (Shelf, a) :=
  let go: Shelf → (Shelf, a) :=
    handle prog() with
      | return result => shelf => (shelf, result)
      | Store.find number, resume => shelf => resume (shelf.at number) shelf
      | Store.put box, resume => shelf =>
        if shelf.has box.number then resume False shelf else resume True { shelf | boxes = [box, ..shelf.boxes] }
  go start

def copy (first second: Nat): {Store} Text := match Store.find first with
  | None => "none"
  | Some box =>
    if box.sealed then "sealed"
    else
      match Store.find second with
        | Some other => other.holds
        | None => if Store.put { box | number = second } then box.holds else "taken"

theorem copyKeeps ∀ (rule: Shelf → Prop) (shelf: Shelf) (first second: Nat)
    (before: rule shelf) (added: ∀ (box: Box) => rule { shelf | boxes = [box, ..shelf.boxes] }):
    rule (onShelf (() => copy first second) shelf).fst :=
  cases then added _

-- Two reads of the same lamps must agree, which only their parts say. Split
-- whole, `anyOn` can be `True` and `allOff` too, so `cases` has to go inside.

type Lamps = { a: Bool, b: Bool, c: Bool, d: Bool }

ability Panel where
  anyOn: () → {Panel} Bool
  allOff: () → {Panel} Bool

def onLamps (lamps: Lamps) (prog: () → {Panel} a): a :=
  handle prog() with
    | return result => result
    | Panel.anyOn (), resume => resume (lamps.a || lamps.b || lamps.c || lamps.d)
    | Panel.allOff (), resume => resume (!lamps.d && !lamps.c && !lamps.b && !lamps.a)

def isBroken (): {Panel} Bool := if Panel.anyOn () then Panel.allOff () else !Panel.allOff ()

theorem neverBroken ∀ (lamps: Lamps): onLamps lamps (() => isBroken ()) = False := cases
