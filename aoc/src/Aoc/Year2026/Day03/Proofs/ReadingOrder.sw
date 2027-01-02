--| Where the cells of a grid are, and in what order: `positionsWhere` on
--| the cells of any rows lists the positions it keeps in reading order, and
--| the positions of one kind of cell are those where `cellAt` finds it.
-- Candidates for Aoc.Common.Proofs: nothing here is about trees.

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Common (Position, cellAt, cells, positionsWhere)
import Aoc.Common.Proofs (keptCell, memCells, memPositionsWhere, rowCells, rowCellsRow, rowsAbove)
import Aoc.Year2026.Day03 (..)
import Std (DecEq, List, Nat, Option, Pair)

--| `later` is on a row further down than `earlier`, or on the same row and
--| further right.
def PositionBefore (earlier later: Position): Prop :=
  earlier.row < later.row ∨ (earlier.row = later.row ∧ earlier.column < later.column)

--| The same of cells by their `(row, column)`, as `gridCells` numbers them.
def CellBefore (earlier later: ((Nat, Nat), a)): Prop :=
  earlier.fst.fst < later.fst.fst ∨ (earlier.fst.fst = later.fst.fst ∧ earlier.fst.snd < later.fst.snd)

theorem rowCellsOrdered ∀ (r: Nat) (row: List a): List.Pairwise CellBefore (rowCells r row) :=
  pairwiseMap _ _ _ row.withIndex (pairwiseWithIndexFrom 0 row) (entry later below =>
    match entry, later with | (column, _), (laterColumn, _) => Inr (byComputing, below))

--| The cells of rows s, s + 1, … come in reading order: a row's own cells
--| by column, and all of them before the rows below.
theorem rowsOrdered ∀ (s: Nat) (rows: List (List a)):
    List.Pairwise CellBefore (List.concat (List.map (List.withIndexFrom s rows) (p => rowCells p.fst p.snd))) :=
  match rows with
    | [] => ()
    | [row, ..rest] =>
      let below := List.concat (List.map (List.withIndexFrom (Succ s) rest) (p => rowCells p.fst p.snd))
      pairwiseAppend CellBefore
        (rowCells s row)
        below
        (rowCellsOrdered s row)
        (rowsOrdered (Succ s) rest)
        (cell inRow later inBelow =>
          let onRow := rowCellsRow s row cell inRow
          let under := rowsAbove (Succ s) rest later.fst (List.memMapIntro below later inBelow Pair.fst)
          Inl (arithmetic))

theorem gridCellsOrdered ∀ (rows: List (List a)): List.Pairwise CellBefore rows.gridCells :=
  rewrite List.flatMapEqConcatMap (p => rowCells p.fst p.snd) (List.withIndex rows) then rowsOrdered 0 rows

--| The positions `positionsWhere` keeps of a grid's cells are in reading
--| order.
theorem positionsWhereOrdered ∀ (rows: List (List a)) (keep: a → Bool):
    List.Pairwise PositionBefore (positionsWhere (cells rows) keep) :=
  let cellsOrdered: List.Pairwise (cell later => PositionBefore cell.fst later.fst) (cells rows) :=
    pairwiseMap CellBefore _ _ rows.gridCells (gridCellsOrdered rows) (cell later before =>
      match cell, later with | ((row, column), _), ((laterRow, laterColumn), _) => before)
  pairwiseFilterMap _ _ _ (cells rows) cellsOrdered (cell later position laterPosition before kept laterKept =>
    match cell, later with
      | (at, tile), (laterAt, laterTile) =>
        let (same, _) := keptCell keep at tile position kept
        let (laterSame, _) := keptCell keep laterAt laterTile laterPosition laterKept
        rewrite <- same, <- laterSame then before)

--| The positions of the cells equal to `wanted` are those where `cellAt`
--| finds it.
theorem memPositionsOf ∀ [auto eq: DecEq a] (rows: List (List a)) (wanted: a) (position: Position):
    position ∈ positionsWhere (cells rows) (== wanted) ↔ cellAt rows position = Some wanted :=
  {
    forward = member =>
      let (tile, inCells, isWanted) := (memPositionsWhere (cells rows) (== wanted) position).forward member
      rewrite <- DecEq.sound isWanted then (memCells rows position tile).forward inCells,
    backward = found =>
      (memPositionsWhere (cells rows) (== wanted) position).backward (
        wanted,
        (memCells rows position wanted).backward found,
        DecEq.refl wanted
      )
  }

--| The cell at a position of rows mapped cell by cell is `f` of the cell
--| there before.
theorem cellAtMap ∀ (rows: List (List a)) (f: a → b) (position: Position):
    cellAt (rows.map (.map f)) position = (cellAt rows position).map f :=
  let mappedRow: (rows.map (.map f)).get position.row = (rows.get position.row).map (.map f) :=
    List.getMap rows _ position.row
  match found: rows.get position.row with
    | None => rewrite mappedRow
    | Some row => rewrite mappedRow then List.getMap row f position.column
