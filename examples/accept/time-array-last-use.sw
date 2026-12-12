-- expect-warning: W-ARRAY-COPY
-- An array change (`set`, `push`, `pop`) costs 1 where it is the array's
-- last use, and a copy, `size + 1`, anywhere else (D3949, docs/syntax.md
-- "Time functions"). A last use is a fresh array, or a variable the
-- definition owns that nothing uses afterwards. Uses in proofs don't count.
import Std (Array, List, Nat)

def hundred: Array Nat := Array.replicate (count := 100) 0

-- A parameter read and then changed: in place. Before last-use charging
-- this was `array.size + 4` (the `set` a copy).
def bumpAt (array: Array Nat) (i: Nat): Array Nat := array.set i (array.getOr i 0 + 1)

theorem bumpAtInPlace ∀ (array: Array Nat) (i: Nat): bumpAt.time array i = 4 := byComputing

-- The old array read after the change: the `set` copies.
def setThenRead (array: Array Nat) (i: Nat): Nat := (array.set i 7).getOr i 0 + array.getOr i 0

theorem setThenReadCopies: setThenRead.time hundred 5 = 105 := byComputing

-- A fresh array changed: in place. It was `2 * count + 3`.
def freshSet (count: Nat): Array Nat := (Array.replicate count 0).set 0 1

theorem freshSetInPlace ∀ (count: Nat): freshSet.time count = count + 3 := byComputing

-- `foldLeft` hands its accumulator to the callback at its last use, so the
-- callback's change is in place: 1 per step, not `size + 1` (this was 314).
def tally (counts: Array Nat) (xs: List Nat): Array Nat := xs.foldLeft counts (acc x => acc.set x (acc.getOr x 0 + 1))

theorem tallyLinear: tally.time hundred [1, 2, 3] = 14 := byComputing

-- A caller passing an array it reads again to `bumpAt`, which changes it,
-- pays the copy there, `size + 1`, on top of `bumpAt`'s 4 (the runtime copies,
-- then writes the copy in place). It was 108, the copy charged inside.
def bumpShared (array: Array Nat): Nat := (bumpAt array 0).size + array.size

theorem bumpSharedCopies: bumpShared.time hundred = 109 := byComputing

-- A table taken apart and rebuilt around its changed array, the old array
-- named only in a proof field (`Graph.IndexTable.setAt`'s shape): in place.
-- It was `cells.size + 2`.
type Sized = { cells: Array Nat, length: Nat, sized: cells.size = length }

def Sized.mark (table: Sized) (i: Nat): Sized := match table with
  | { cells, length, sized } => { cells = cells.set i 1, length, sized = rewrite Array.sizeSet cells i 1 then sized }

theorem markInPlace ∀ (table: Sized) (i: Nat): Sized.mark.time table i = 2 := byComputing

-- An `if` in a callback: its arms are the accumulator's last use, so the
-- `set` in the one arm is in place (the key of its verdict is the call's
-- span, inside the arm). It was `size + 1` more, 124 here.
def fillEven (xs: List Nat) (array: Array Nat): Array Nat :=
  xs.foldLeft array (acc k => if k % 2 == 0 then acc.set k 1 else acc)

theorem fillEvenInPlace: fillEven.time [1, 2, 3] hundred = 24 := byComputing

-- A field read at the record's last use, in each arm of an `if`: in place.
type Board = { turn: Nat, cells: Array Nat }

def Board.mark (board: Board) (i: Nat): Array Nat := if i == 0 then board.cells.set 0 7 else board.cells.set 1 8

theorem markInPlaceIf ∀ (board: Board): Board.mark.time board 0 = 4 ∧ Board.mark.time board 1 = 4 :=
  Both byComputing byComputing
