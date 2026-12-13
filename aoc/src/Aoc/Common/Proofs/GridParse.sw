--| The grid parser keeps the puzzles' promise: a grid that `parseGrid`
--| reads is a rectangle with at least one cell. A day's own parser
--| built on it gets the same from `checkedGrid`.
-- (D2108)

namespace Aoc.Common.Proofs
import Aoc.Common (..)
import Std (Bool, DecEq, Decidable, Eq, Fail, List, Nat, Option, Parse, Result, Void)

--| A grid `parseGrid` reads is a rectangle, with a row and a column.
theorem parseGridRectangle ∀ (input: Text) (cell: () → {Parse Char} a) (grid: Grid a)
    (parsed: Fail.toResult (() => parseGrid input cell) = Ok grid):
    grid.Rectangle ∧ 0 < grid.width ∧ 0 < grid.height :=
  checkedGrid _ grid parsed

--| Whatever reads the rows, `checkGrid` passes on only a rectangle with a
--| cell.
theorem checkedGrid ∀ (read: () → {Fail} List (List a)) (grid: Grid a)
    (parsed: Fail.toResult (() => checkGrid (read ())) = Ok grid):
    grid.Rectangle ∧ 0 < grid.width ∧ 0 < grid.height :=
  let split := rewrite Fail.toResultThen read checkGrid at parsed
  Result.flatMapEqOk (Fail.toResult read) (x => Fail.toResult (() => checkGrid x)) grid split (rows _ checked =>
    checkGridOk rows grid checked)

--| `checkGrid` keeps its rows, and only if the first has a cell and each is
--| as long as the first.
theorem checkGridOk ∀ (rows: List (List a)) (grid: Grid a)
    (h: Fail.toResult (() => checkGrid rows) = Ok grid):
    grid.Rectangle ∧ 0 < grid.width ∧ 0 < grid.height :=
  match Nat.decEq (firstWidth rows) 0 with
    | { holds = False, sound = _, complete = c } =>
      let wide: firstWidth rows ≠ 0 := e => Bool.falseNotTrue (c e)
      match e: firstRagged rows with
        | None =>
          let same: rows = grid.rows := Eq.cong Grid.rows (Result.okInjective h)
          let notRagged :=
            List.findNoneAll rows
              (.length != firstWidth rows)
              (List.findWithIndexFromNone (.length != firstWidth rows) 0 rows e)
          let widthIs: grid.width = firstWidth rows := rewrite same then grid.widthIs
          let heightIs: grid.height = rows.length := rewrite same then grid.heightIs
          rewrite <- same then
            Both
              (row member =>
                rewrite widthIs then
                  DecEq.neFalse row.length
                    (firstWidth rows)
                    (Bool.notTrue _ (List.allMem _ row rows (List.allToAll _ rows notRagged) member)))
              (Both (arithmetic) (rewrite heightIs then tallOfWide rows (arithmetic)))

--| `checkGrid` passes its rows on unchanged.
theorem checkGridRows ∀ (rows: List (List a)) (grid: Grid a)
    (h: Fail.toResult (() => checkGrid rows) = Ok grid):
    rows = grid.rows :=
  match Nat.decEq (firstWidth rows) 0 with
    | { holds = False, sound = _, complete = _ } =>
      match ragged: firstRagged rows with
        | None => Eq.cong Grid.rows (Result.okInjective h)

--| Rows whose first has a cell are at least one.
theorem tallOfWide ∀ (rows: List (List a)) (wide: 0 < firstWidth rows): 0 < rows.length := match rows with
  | [first, ..rest] => arithmetic

--| The converse of `checkGridOk`: a grid that is a rectangle, with a cell, is
--| what `checkGrid` makes of its own rows.
theorem checkGridComplete ∀ (grid: Grid a) (rectangle: grid.Rectangle):
    Fail.toResult (() => checkGrid grid.rows) = Ok grid :=
  match Nat.decEq (firstWidth grid.rows) 0 with
    | { holds = True, sound = s, complete = _ } =>
      Void.impossible (grid.widthNonZero (rewrite grid.widthIs then s byComputing))
    | { holds = False, sound = _, complete = _ } =>
      match ragged: firstRagged grid.rows with
        | Some (index, row) =>
          Void.impossible
            (Option.noneNotSome
              (index, row)
              (Eq.trans
                (Eq.flipped
                  (List.findNoneWithIndexFrom
                    (.length != firstWidth grid.rows)
                    0
                    grid.rows
                    (List.findNoneOfMem (.length != firstWidth grid.rows) grid.rows (row member =>
                      rewrite rectangle row member, grid.widthIs then DecEq.neSelf (firstWidth grid.rows)))))
                ragged))
        | None =>
          match grid with
            | { rows, height, width, heightIs, widthIs, nonEmpty } =>
              Eq.cong Ok (gridCached rows height width heightIs widthIs nonEmpty)

--| A grid is what `Grid.of` makes of its rows: the cached height and width
--| are those of the rows, whatever proofs say so.
theorem gridCached ∀ (rows: List (List a)) (height width: Nat)
    (heightIs: height = rows.length)
    (widthIs: width = firstWidth rows)
    (nonEmpty: (firstWidth rows == 0) = False):
    Grid.of rows [nonEmpty := nonEmpty] = ({ rows, height, width, heightIs, widthIs, nonEmpty }: Grid a) :=
  J
    (tall tallIs =>
      Grid.of rows [nonEmpty := nonEmpty]
        = ({ rows, height = tall, width, heightIs = Eq.flipped tallIs, widthIs, nonEmpty }: Grid a))
    (J
      (wide wideIs =>
        Grid.of rows [nonEmpty := nonEmpty]
          = ({
            rows,
            height = rows.length,
            width = wide,
            heightIs = byComputing,
            widthIs = Eq.flipped wideIs,
            nonEmpty
          }: Grid a))
      byComputing
      (Eq.flipped widthIs))
    (Eq.flipped heightIs)

--| Grids with the same rows are equal: the cached size and the proofs
--| follow from the rows.
theorem gridSameRows ∀ (grid other: Grid a) (same: grid.rows = other.rows): grid = other := match grid, other with
  | { rows, height, width, heightIs, widthIs, nonEmpty }, {
      rows = otherRows,
      height = otherHeight,
      width = otherWidth,
      heightIs = otherHeightIs,
      widthIs = otherWidthIs,
      nonEmpty = otherNonEmpty
    } =>
    let swap :=
      J
        (others _ =>
          ∀ (kept: (firstWidth others == 0) = False) => Grid.of rows [nonEmpty := nonEmpty]
            = Grid.of others [nonEmpty := kept])
        (kept => byComputing)
        same
    calc ({ rows, height, width, heightIs, widthIs, nonEmpty }: Grid a)
      _ = Grid.of rows [nonEmpty := nonEmpty] := Eq.flipped (gridCached rows height width heightIs widthIs nonEmpty)
      _ = Grid.of otherRows [nonEmpty := otherNonEmpty] := swap otherNonEmpty
      _ = ({
          rows = otherRows,
          height = otherHeight,
          width = otherWidth,
          heightIs = otherHeightIs,
          widthIs = otherWidthIs,
          nonEmpty = otherNonEmpty
        }: Grid a) := gridCached otherRows otherHeight otherWidth otherHeightIs otherWidthIs otherNonEmpty

--| The converse of `parseGridRectangle`: a rectangular grid
--| whose rows `Parse.eachLine` reads off the lines is what `parseGrid` reads.
theorem parseGridComplete ∀ (input: Text) (cell: () → {Parse Char} a) (grid: Grid a) (rectangle: grid.Rectangle)
    (rowsRead: Fail.toResult (() => Parse.eachLine input (() => Parse.many1 cell |> .toList)) = Ok grid.rows):
    Fail.toResult (() => parseGrid input cell) = Ok grid :=
  rewrite Fail.toResultThen (() => Parse.eachLine input (() => Parse.many1 cell |> .toList)) checkGrid, rowsRead then
    checkGridComplete grid rectangle
