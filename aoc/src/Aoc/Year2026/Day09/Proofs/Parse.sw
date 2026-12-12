--| The parser reads exactly the sketch: if `parseBoard` reads `input`, each line of it is its row of
--| the grid, a character a tile, and the grid is a rectangle; and every such input is read.

namespace Aoc.Year2026.Day09.Proofs.Parse
import Aoc.Common (Grid, checkGrid, parseGrid)
import Aoc.Common.Proofs (checkGridRows, parseGridComplete, parseGridRectangle)
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (Sketches, symbol)
import Std (Bool, Char, Eq, Fail, List, NonEmptyList, Parse, Result, Text, Void)

--| The cell parser `parseGridWith` makes from `parseBoard`'s legend.
def tile(): {Parse Char} Tile := Parse.pick [
  ("#", Obstruction),
  (".", Damaged),
  ("|", Trace Vertical),
  ("-", Trace Horizontal),
  ("F", Trace DownRight),
  ("7", Trace DownLeft),
  ("L", Trace UpRight),
  ("J", Trace UpLeft)
]

def allTiles: NonEmptyList Tile :=
  [Obstruction, Damaged, Trace Vertical, Trace Horizontal, Trace DownRight, Trace DownLeft, Trace UpRight, Trace UpLeft]

theorem readsTile: Parse.Reads tile (read tile => read = [symbol tile]) :=
  Parse.readsWeaken (Parse.readsPickBy allTiles (tile => (symbol tile).toText)) (read tile (Both member same) =>
    match tile with
      | Obstruction | Damaged => same
      | Trace (Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft) => same)

theorem gridSketched ∀ (input: Text) (grid: Grid Tile)
    (parsed: Fail.toResult (() => parseGrid input tile) = Ok grid):
    List.All2 (line row => line = row.map symbol) (input.lines.map Text.toList) grid.rows :=
  let split :=
    rewrite Fail.toResultThen (() => Parse.eachLine input (() => Parse.many1 tile |> .toList)) checkGrid at parsed
  Result.flatMapEqOk _ (rows => Fail.toResult (() => checkGrid rows)) grid split (rows read checked =>
    rewrite <- checkGridRows rows grid checked then
      Parse.eachLineReads input
        (() => Parse.many1 tile |> .toList) _
        rows
        read
        (Parse.readsWeaken
          (Parse.readsMap (() => Parse.many1 tile) NonEmptyList.toList _ (Parse.readsMany1 tile _ readsTile))
          (line values h =>
            match h with
              | Witness tiles (Both each same) => rewrite same then Parse.eachChars symbol line tiles.toList each)))

--| The grid `parseBoard` reads is the sketch the input draws.
theorem parseSketched ∀ (input: Text) (grid: Grid Tile)
    (parsed: Fail.toResult (() => parseBoard input) = Ok grid):
    Sketches input grid :=
  Both (gridSketched input grid parsed) (And.left (parseGridRectangle input tile grid parsed))

--| The characters a sketch is drawn with.
def isTileChar (char: Char): Bool :=
  char == '#' ∨ char == '.' ∨ char == '|' ∨ char == '-' ∨ char == 'F' ∨ char == '7' ∨ char == 'L' ∨ char == 'J'

theorem isTileCharSymbol ∀ (kind: Tile): isTileChar (symbol kind) = True := match kind with
  | Obstruction | Damaged => byComputing
  | Trace (Vertical | Horizontal | DownRight | DownLeft | UpRight | UpLeft) => byComputing

theorem runsTile ∀ (kind: Tile) (rest: List Char)
    (allowed: isTileChar (symbol kind) = True):
    Parse.Runs tile [symbol kind] rest kind :=
  match kind with
    | Obstruction =>
      Parse.runsPick [] "#"
        (Obstruction)
        [
          (".", Damaged),
          ("|", Trace Vertical),
          ("-", Trace Horizontal),
          ("F", Trace DownRight),
          ("7", Trace DownLeft),
          ("L", Trace UpRight),
          ("J", Trace UpLeft)
        ]
        rest
        (byComputing)
    | Damaged =>
      Parse.runsPick
        [("#", Obstruction)]
        "."
        (Damaged)
        [
          ("|", Trace Vertical),
          ("-", Trace Horizontal),
          ("F", Trace DownRight),
          ("7", Trace DownLeft),
          ("L", Trace UpRight),
          ("J", Trace UpLeft)
        ]
        rest
        (Both byComputing byComputing)
    | Trace Vertical =>
      Parse.runsPick
        [("#", Obstruction), (".", Damaged)]
        "|"
        (Trace Vertical)
        [
          ("-", Trace Horizontal),
          ("F", Trace DownRight),
          ("7", Trace DownLeft),
          ("L", Trace UpRight),
          ("J", Trace UpLeft)
        ]
        rest
        (Both byComputing (Both byComputing byComputing))
    | Trace Horizontal =>
      Parse.runsPick
        [("#", Obstruction), (".", Damaged), ("|", Trace Vertical)]
        "-"
        (Trace Horizontal)
        [("F", Trace DownRight), ("7", Trace DownLeft), ("L", Trace UpRight), ("J", Trace UpLeft)]
        rest
        (Both byComputing (Both byComputing (Both byComputing byComputing)))
    | Trace DownRight =>
      Parse.runsPick
        [("#", Obstruction), (".", Damaged), ("|", Trace Vertical), ("-", Trace Horizontal)]
        "F"
        (Trace DownRight)
        [("7", Trace DownLeft), ("L", Trace UpRight), ("J", Trace UpLeft)]
        rest
        (Both byComputing (Both byComputing (Both byComputing (Both byComputing byComputing))))
    | Trace DownLeft =>
      Parse.runsPick
        [("#", Obstruction), (".", Damaged), ("|", Trace Vertical), ("-", Trace Horizontal), ("F", Trace DownRight)]
        "7"
        (Trace DownLeft)
        [("L", Trace UpRight), ("J", Trace UpLeft)]
        rest
        (Both byComputing (Both byComputing (Both byComputing (Both byComputing (Both byComputing byComputing)))))
    | Trace UpRight =>
      Parse.runsPick
        [
          ("#", Obstruction),
          (".", Damaged),
          ("|", Trace Vertical),
          ("-", Trace Horizontal),
          ("F", Trace DownRight),
          ("7", Trace DownLeft)
        ]
        "L"
        (Trace UpRight)
        [("J", Trace UpLeft)]
        rest
        (Both byComputing
          (Both byComputing (Both byComputing (Both byComputing (Both byComputing (Both byComputing byComputing))))))
    | Trace UpLeft =>
      Parse.runsPick
        [
          ("#", Obstruction),
          (".", Damaged),
          ("|", Trace Vertical),
          ("-", Trace Horizontal),
          ("F", Trace DownRight),
          ("7", Trace DownLeft),
          ("L", Trace UpRight)
        ]
        "J"
        (Trace UpLeft)
        []
        rest
        (Both byComputing
          (Both byComputing
            (Both byComputing (Both byComputing (Both byComputing (Both byComputing (Both byComputing byComputing)))))))

--| A tile's character is not the start of another tile's, where `char` isn't a tile character.
theorem tileAbsent ∀ (first char: Char) (more: List Char)
    (member: isTileChar first = True)
    (stops: isTileChar char = False):
    Text.stripPrefixChars [first] [char, ..more] = None :=
  match same: Text.sameChar first char with
    | True => cases
    | False => byComputing

theorem declinesTile ∀ (input: List Char) (stops: Parse.CannotStart isTileChar input): Parse.Declines tile input :=
  Parse.declinesPick _ input
    (match input with
      | [] =>
        Both byComputing
          (Both byComputing
            (Both byComputing
              (Both byComputing
                (Both byComputing (Both byComputing (Both byComputing (Both byComputing byComputing)))))))
      | [char, ..more] =>
        let stop := stops char more byComputing
        Both
          (tileAbsent '#' char more byComputing stop)
          (Both
            (tileAbsent '.' char more byComputing stop)
            (Both
              (tileAbsent '|' char more byComputing stop)
              (Both
                (tileAbsent '-' char more byComputing stop)
                (Both
                  (tileAbsent 'F' char more byComputing stop)
                  (Both
                    (tileAbsent '7' char more byComputing stop)
                    (Both
                      (tileAbsent 'L' char more byComputing stop)
                      (Both (tileAbsent 'J' char more byComputing stop) byComputing))))))))

theorem allTileChars ∀ (row: List Tile): (row.map symbol).all isTileChar = True := match row with
  | [] => byComputing
  | [kind, ..more] => rewrite isTileCharSymbol kind then allTileChars more

theorem runsRow ∀ (line: List Char) (row: List Tile)
    (written: line = row.map symbol)
    (nonEmpty: row ≠ []):
    Parse.Runs (() => Parse.many1 tile |> .toList) line [] row :=
  match row, nonEmpty with
    | [], nonEmpty2 => (nonEmpty2 byComputing).impossible
    | [first, ..more], nonEmpty2 =>
      rewrite written then
        Parse.runsMap
          (() => Parse.many1 tile)
          NonEmptyList.toList _
          []
          (NonEmptyList.cons first more)
          (Parse.runsMany1Symbols tile symbol isTileChar runsTile declinesTile first more []
            (allTileChars [first, ..more])
            (char more2 found => Void.impossible (List.consNotNil char more2 found.flipped)))

--| Input drawing a sketch is read as that grid.
theorem parseComplete ∀ (input: Text) (grid: Grid Tile)
    (sketched: Sketches input grid):
    Fail.toResult (() => parseBoard input) = Ok grid :=
  match sketched with
    | Both lines rectangle =>
      let rowsRead: Fail.toResult (() => Parse.eachLine input (() => Parse.many1 tile |> .toList)) = Ok grid.rows :=
        Parse.runsEachLine input
          (() => Parse.many1 tile |> .toList)
          grid.rows
          (List.all2WeakenMem _ _
            (line row member same =>
              runsRow line row same (rowEmpty =>
                grid.widthNonZero (Eq.trans (rectangle row member).flipped (rewrite rowEmpty))))
            lines)
      parseGridComplete input tile grid rectangle rowsRead
