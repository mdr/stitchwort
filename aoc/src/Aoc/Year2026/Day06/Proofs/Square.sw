--| Facts about the square of positions: adjacency as one step apart, and the positions next to one
--| inside the square.

namespace Aoc.Year2026.Day06.Proofs
import Aoc.Year2026.Day06 (..)
import Aoc.Year2026.Day06.Spec (..)
import Aoc.Common (Position, adjacent)
import Aoc.Common.Proofs (adjacentNeighbour, neighbourAdjacent, neighboursDistinct, positionExt)
import Std (Iff, List, Nat)

def gap (a b: Nat): Nat := (a - b) + (b - a)

--| How many steps apart two positions are, along rows and columns.
def stepsApart (position other: Position): Nat := gap position.row other.row + gap position.column other.column

theorem adjacentSteps ∀ (position other: Position): Adjacent position other ↔ stepsApart position other = 1 := {
  forward = match
    | Inl (Both rows (Inl right)) => arithmetic
    | Inl (Both rows (Inr left)) => arithmetic
    | Inr (Both columns (Inl down)) => arithmetic
    | Inr (Both columns (Inr up)) => arithmetic,
  backward = one =>
    if rows: position.row = other.row then
      Inl (Both rows (if right: position.column + 1 = other.column then Inl right else Inr arithmetic))
    else Inr (Both arithmetic (if down: position.row + 1 = other.row then Inl down else Inr arithmetic))
}

--| One of the square's eight symmetries: a reflection in the diagonal or not, then the rows reversed
--| or not, and the columns.
type Symmetry = { transposed: Bool, rowsReversed: Bool, columnsReversed: Bool }

def reverseIf (reversed: Bool) (side index: Nat): Nat := if reversed then side - 1 - index else index

def Symmetry.apply (symmetry: Symmetry) (side: Nat) (position: Position): Position :=
  let turned: Position := if symmetry.transposed then { row = position.column, column = position.row } else position
  {
    row = reverseIf symmetry.rowsReversed side turned.row,
    column = reverseIf symmetry.columnsReversed side turned.column
  }

def Symmetry.undo (symmetry: Symmetry) (side: Nat) (position: Position): Position :=
  let row := reverseIf symmetry.rowsReversed side position.row
  let column := reverseIf symmetry.columnsReversed side position.column
  if symmetry.transposed then { row = column, column = row } else { row, column }

theorem applyInSquare ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    InSquare side (symmetry.apply side position) :=
  let (rowIn, columnIn) := inside
  match symmetry with | { transposed, rowsReversed, columnsReversed } => cases

theorem undoInSquare ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    InSquare side (symmetry.undo side position) :=
  let (rowIn, columnIn) := inside
  match symmetry with | { transposed, rowsReversed, columnsReversed } => cases

theorem applyUndo ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    symmetry.apply side (symmetry.undo side position) = position :=
  let (rowIn, columnIn) := inside
  match symmetry with | { transposed, rowsReversed, columnsReversed } => positionExt _ _ cases cases

theorem undoApply ∀ (symmetry: Symmetry) (side: Nat) (position: Position)
    (inside: InSquare side position):
    symmetry.undo side (symmetry.apply side position) = position :=
  let (rowIn, columnIn) := inside
  match symmetry with | { transposed, rowsReversed, columnsReversed } => positionExt _ _ cases cases

theorem applyInjective ∀ (symmetry: Symmetry) (side: Nat) (position other: Position)
    (inside: InSquare side position)
    (otherInside: InSquare side other)
    (same: symmetry.apply side position = symmetry.apply side other):
    position = other :=
  calc position
    _ = symmetry.undo side (symmetry.apply side position) := (undoApply symmetry side position inside).flipped
    _ = symmetry.undo side (symmetry.apply side other) := rewrite same
    _ = other := undoApply symmetry side other otherInside

theorem stepsApartApply ∀ (symmetry: Symmetry) (side: Nat) (position other: Position)
    (inside: InSquare side position)
    (otherInside: InSquare side other):
    stepsApart (symmetry.apply side position) (symmetry.apply side other) = stepsApart position other :=
  let (rowIn, columnIn) := inside
  let (otherRowIn, otherColumnIn) := otherInside
  match symmetry with
    | { transposed, rowsReversed, columnsReversed } =>
      cases then arithmetic [
        gapReverseIf rowsReversed side position.row other.row rowIn otherRowIn,
        gapReverseIf rowsReversed side position.column other.column columnIn otherColumnIn,
        gapReverseIf columnsReversed side position.row other.row rowIn otherRowIn,
        gapReverseIf columnsReversed side position.column other.column columnIn otherColumnIn
      ]

theorem gapReverseIf ∀ (reversed: Bool) (side a b: Nat)
    (aIn: a < side)
    (bIn: b < side):
    gap (reverseIf reversed side a) (reverseIf reversed side b) = gap a b :=
  cases

theorem adjacentApply ∀ (symmetry: Symmetry) (side: Nat) (position other: Position)
    (inside: InSquare side position)
    (otherInside: InSquare side other):
    Adjacent (symmetry.apply side position) (symmetry.apply side other) ↔ Adjacent position other :=
  Iff.trans
    (adjacentSteps (symmetry.apply side position) (symmetry.apply side other))
    (rewrite stepsApartApply symmetry side position other inside otherInside then
      Iff.symm (adjacentSteps position other))

--| Every symmetry keeps the middle where it is.
theorem applyMiddle ∀ (symmetry: Symmetry) (side: Nat)
    (odd: side % 2 = 1):
    symmetry.apply side (middle side) = middle side :=
  match symmetry with
    | { transposed, rowsReversed, columnsReversed } =>
      positionExt _ _ (cases then arithmetic [Nat.divModEq side 2]) (cases then arithmetic [Nat.divModEq side 2])

theorem adjacentReads ∀ (position other: Position): Adjacent position other ↔ adjacent position other = True := {
  forward = match
    | Inl (Both rows (Inl right)) => Inl (Both rows (Inl right))
    | Inl (Both rows (Inr left)) => Inl (Both rows (Inr left))
    | Inr (Both columns (Inl down)) => Inr (Both columns (Inl down))
    | Inr (Both columns (Inr up)) => Inr (Both columns (Inr up)),
  backward = match
    | Inl (Both rows (Inl right)) => Inl (Both rows.read (Inl right.read))
    | Inl (Both rows (Inr left)) => Inl (Both rows.read (Inr left.read))
    | Inr (Both columns (Inl down)) => Inr (Both columns.read (Inl down.read))
    | Inr (Both columns (Inr up)) => Inr (Both columns.read (Inr up.read))
}

theorem inSquareReads ∀ (side: Nat) (position: Position): InSquare side position ↔ position.within side side = True :=
  { forward = inside => Both inside.left inside.right, backward = inside => Both inside.left inside.right }

theorem memGridNeighbours ∀ (side: Nat) (position other: Position):
    other ∈ gridNeighbours side position ↔ Adjacent position other ∧ InSquare side other :=
  {
    forward = member =>
      let (near, inside) := List.memFilterElim position.neighbours (.within side side) member
      Both
        ((adjacentReads position other).backward (neighbourAdjacent position other near))
        ((inSquareReads side other).backward inside),
    backward = (near, inside) =>
      List.memFilterIntro position.neighbours
        (.within side side)
        (adjacentNeighbour position other ((adjacentReads position other).forward near))
        ((inSquareReads side other).forward inside)
  }

theorem gridNeighboursDistinct ∀ (side: Nat) (position: Position): List.Distinct (gridNeighbours side position) :=
  List.distinctFilter position.neighbours (.within side side) (neighboursDistinct position)

--| One neighbour for each side of the position the square goes on past.
theorem gridNeighboursLength ∀ (side: Nat) (position: Position)
    (inside: InSquare side position):
    (gridNeighbours side position).length
      = (if 0 < position.row then 1 else 0)
        + (if position.row + 1 < side then 1 else 0)
        + (if 0 < position.column then 1 else 0)
        + (if position.column + 1 < side then 1 else 0) :=
  let (rowIn, columnIn) := inside
  match position with
    | { row = Zero, column = Zero } => cases
    | { row = Zero, column = Succ column } => cases
    | { row = Succ row, column = Zero } => cases
    | { row = Succ row, column = Succ column } => cases
