--| The parser reads exactly the puzzle's map: the trees `parseTrees` lists
--| are the locations of the `#`s, in reading order. The same list can be
--| read off any text, parsed or not (`treesIn`), which is what makes the
--| squares of every input a set.

namespace Aoc.Year2026.Day03.Proofs
import Aoc.Common (Grid, Position, cellAt, cells, checkGrid, parseGrid, positionsWhere)
import Aoc.Common.Proofs (cellAtElim, checkGridRows)
import Aoc.Year2026.Day03 (..)
import Aoc.Year2026.Day03.Spec (..)
import Std (Char, Fail, Iff, List, NonEmptyList, Option, Parse, Result, Text)

--| The locations of the cells equal to `wanted`, in reading order.
def locationsOf [auto eq: DecEq a] (rows: List (List a)) (wanted: a): List Location :=
  positionsWhere (cells rows) (== wanted) |> .map .toCoords

theorem locationsOfOrdered ∀ [auto eq: DecEq a] (rows: List (List a)) (wanted: a):
    InReadingOrder (locationsOf rows wanted) :=
  pairwiseMap PositionBefore ComesBefore _ _ (positionsWhereOrdered rows (== wanted)) (position later before => cases)

theorem memLocationsOf ∀ [auto eq: DecEq a] (rows: List (List a)) (wanted: a) (location: Location):
    location ∈ locationsOf rows wanted
      ↔ ∃ (position: Position) => location = position.toCoords ∧ cellAt rows position = Some wanted :=
  {
    forward = member =>
      let (position, inPositions, same) := List.memMapElim Position.toCoords location _ member
      (position, same.flipped, (memPositionsOf rows wanted position).forward inPositions),
    backward = (position, same, found) =>
      rewrite same then
        List.memMapIntro _ position ((memPositionsOf rows wanted position).backward found) Position.toCoords
  }

--| The characters of the map, line by line.
def mapRows (input: Text): List (List Char) := input.lines.map Text.toList

--| A tree stands at a location exactly when the map has a `#` at its
--| position.
theorem treeAtCell ∀ (input: Text) (location: Location):
    TreeAt input location
      ↔ ∃ (position: Position) => location = position.toCoords ∧ cellAt (mapRows input) position = Some '#' :=
  {
    forward = (row, column, line, same, atRow, atColumn) =>
      ({ row, column }, same, rewrite List.getMap input.lines Text.toList row, atRow then atColumn),
    backward = (position, same, found) =>
      let (chars, atRow, atColumn) := cellAtElim (mapRows input) position '#' found
      let lineRead: (input.lines.get position.row).map Text.toList = Some chars :=
        rewrite <- List.getMap input.lines Text.toList position.row then atRow
      Option.mapEqSome (input.lines.get position.row) Text.toList chars lineRead (line atLine isChars =>
        (position.row, position.column, line, same, atLine, rewrite isChars then atColumn))
  }

--| The trees of any text: the locations of its `#`s, in reading order.
def treesIn (input: Text): List Location := locationsOf (mapRows input) '#'

theorem memTreesIn ∀ (input: Text) (location: Location): location ∈ treesIn input ↔ TreeAt input location :=
  Iff.trans (memLocationsOf (mapRows input) '#' location) (Iff.symm (treeAtCell input location))

-- The parser

--| How the map writes each spot.
def symbol: Spot → Char
  | Tree => '#'
  | Ground => '.'

--| The cell parser `parseGridWith` makes from `parseTrees`'s legend.
def spot(): {Parse Char} Spot := Parse.pick [("#", Tree), (".", Ground)]

theorem readsSpot: Parse.Reads spot (read spot => read = [symbol spot]) :=
  Parse.readsWeaken (Parse.readsPickBy [Tree, Ground] (spot => (symbol spot).toText)) (read spot (member, same) =>
    match spot with | Tree | Ground => same)

--| Every line a grid of spots is read from is its row written out.
theorem gridWritten ∀ (input: Text) (grid: Grid Spot)
    (parsed: Fail.toResult (() => parseGrid input spot) = Ok grid):
    mapRows input = grid.rows.map (.map symbol) :=
  let split :=
    rewrite Fail.toResultThen (() => Parse.eachLine input (() => Parse.many1 spot |> .toList)) checkGrid at parsed
  Result.flatMapEqOk _ (rows => Fail.toResult (() => checkGrid rows)) grid split (rows read checked =>
    rewrite <- checkGridRows rows grid checked then
      List.all2Map
        (mapRows input)
        rows
        (Parse.eachLineReads input
          (() => Parse.many1 spot |> .toList) _
          rows
          read
          (Parse.readsWeaken
            (Parse.readsMap (() => Parse.many1 spot) NonEmptyList.toList _ (Parse.readsMany1 spot _ readsSpot))
            (line values (spots, each, same) => rewrite same then Parse.eachChars symbol line spots.toList each))))

--| The map has a `#` exactly where the grid read from it has a tree.
theorem treeCell ∀ (rows: List (List Spot)) (position: Position):
    cellAt (rows.map (.map symbol)) position = Some '#' ↔ cellAt rows position = Some Tree :=
  rewrite cellAtMap rows symbol position then { forward = written => cases, backward = tree => cases }

--| What `parseTrees` reads is the trees of a grid whose rows the map
--| writes out.
theorem parseTreesGrid ∀ (input: Text) (trees: List Location)
    (parsed: Fail.toResult (() => parseTrees input) = Ok trees):
    ∃ (grid: Grid Spot) => mapRows input = grid.rows.map (.map symbol) ∧ trees = locationsOf grid.rows Tree :=
  let split :=
    rewrite Fail.toResultThen (() => (parseGrid input spot).positionsWhere (== Tree)) (.map Position.toCoords) at parsed
  Result.flatMapEqOk _
    (positions => Fail.toResult (() => positions.map Position.toCoords))
    trees
    split
    (positions found mapped =>
      let splitGrid := rewrite Fail.toResultThen (() => parseGrid input spot) (.positionsWhere (== Tree)) at found
      Result.flatMapEqOk _
        (grid => Fail.toResult (() => grid.positionsWhere (== Tree)))
        positions
        splitGrid
        (grid read kept =>
          let samePositions: grid.positionsWhere (== Tree) = positions := Result.okInjective kept
          let sameTrees: positions.map Position.toCoords = trees := Result.okInjective mapped
          (grid, gridWritten input grid read, rewrite <- sameTrees, <- samePositions)))

theorem gridWrittenExample: mapRows "#.\n.#\n" = [[Tree, Ground], [Ground, Tree]].map (.map symbol) :=
  gridWritten "#.\n.#\n" (Grid.of [[Tree, Ground], [Ground, Tree]]) byComputing
