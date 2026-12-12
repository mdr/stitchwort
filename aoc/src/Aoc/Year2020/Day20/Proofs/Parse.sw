--| The parser reads exactly the puzzle's format: if `parseJigsaw` reads
--| `input`, the input is the tiles written out, as `Spec.JigsawWritten`
--| says, then any line breaks.

namespace Aoc.Year2020.Day20.Proofs
import Aoc.Year2020.Day20 (..)
import Aoc.Year2020.Day20.Spec (JigsawWritten, PixelWritten, RowWritten, TileWritten)
import Std (Char, Fail, List, NonEmptyList, Parse, Text)

theorem readsPixel: Parse.Reads pixel PixelWritten :=
  Parse.readsWeaken (Parse.readsPickBy [Rough, Calm] Pixel.symbol) (read value (Both member same) =>
    match value with
      | Rough => Inl (Both same byComputing)
      | Calm => Inr (Both same byComputing))

theorem readsRow: Parse.Reads pixelRow RowWritten :=
  Parse.readsThen (Parse.readsMany1 pixel PixelWritten readsPixel) (pixelsRead pixels each =>
    Parse.readsDone pixels.toList
      (Both (rewrite List.appendNil pixelsRead then each) (NonEmptyList.toListNotNil pixels)))

theorem readsTile: Parse.Reads tile TileWritten :=
  Parse.readsThen
    (Parse.readsBetween "Tile " ":" Parse.nat _ Parse.readsNat)
    (headRead id (Witness idRead (Both split idWritten)) =>
      Parse.readsThen Parse.readsNewline (breakRead u3 break =>
        Parse.readsThen (Parse.readsLines pixelRow RowWritten readsRow) (rowsRead rows rowsWritten =>
          Parse.readsDone
            { id, image = { rows = rows.toList } }
            (Witness idRead
              (Witness breakRead
                (Witness rowsRead
                  (Both
                    (rewrite split, List.appendNil rowsRead then
                      List.appendAssoc ("Tile ".toList ++ idRead) ":".toList (breakRead ++ rowsRead))
                    (Both idWritten (Both break (Witness rows (Both rowsWritten byComputing)))))))))))

theorem readsJigsaw: Parse.Reads jigsaw JigsawWritten :=
  Parse.readsThen (Parse.readsSections tile TileWritten readsTile) (tilesRead tiles written =>
    Parse.readsDone
      { tiles = tiles.toList }
      (Witness tiles (Both (rewrite List.appendNil tilesRead then written) byComputing)))

theorem parseWritten ∀ (input: Text) (parsed: Jigsaw)
    (h: Fail.toResult (() => parseJigsaw input) = Ok parsed):
    ∃ (read: List Char) => ∃ (ending: List Char) => input.toList = read ++ ending
      ∧ JigsawWritten read parsed
      ∧ ending.all (char => char == '\n' ∨ char == '\r') = True :=
  Parse.allReads input Aoc.Year2020.Day20.jigsaw JigsawWritten parsed h readsJigsaw
