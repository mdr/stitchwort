-- A legend parser, `Parse.pick` over a table made from the printer, run and
-- declined by one line each: `Parse.runsPickBy` asks only that the words are
-- prefix-free and `Parse.declinesPickBy` that each starts with a legend
-- character, both computed by `byComputing`, instead of the table restated
-- around each tile and a `Both` per word.

import Std (Char, List, NonEmptyList, Parse)

type Tile = | Wall | Floor | Door

def Tile.symbol: (tile: Tile) → Char
  | Wall => '#'
  | Floor => '.'
  | Door => '+'

def allTiles: NonEmptyList Tile := [Wall, Floor, Door]

def tile(): {Parse Char} Tile := Parse.pick (allTiles.map (kind => (kind.symbol.toText, kind)))

def isTileChar (char: Char): Bool := char == '#' ∨ char == '.' ∨ char == '+'

theorem everyTile ∀ (kind: Tile): kind ∈ allTiles.toList := match kind with
  | Wall => Inl byComputing
  | Floor => Inr (Inl byComputing)
  | Door => Inr (Inr (Inl byComputing))

theorem runsTile ∀ (kind: Tile) (rest: List Char): Parse.Runs tile [kind.symbol] rest kind :=
  Parse.runsPickBy allTiles .symbol.toText kind rest (everyTile kind) byComputing

theorem declinesTile ∀ (input: List Char) (stops: Parse.CannotStart isTileChar input): Parse.Declines tile input :=
  Parse.declinesPickBy allTiles .symbol.toText isTileChar input byComputing stops

test "a legend character reads its tile" := Parse.run ['+', '#'] tile == Ok Door
