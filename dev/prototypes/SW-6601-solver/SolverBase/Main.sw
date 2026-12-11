namespace Aoc.Scratch.SolverBase
import Std (Fail, IO)
import Aoc.Year2026.Day09 (Board, solvePart1)

def runPart1(): {IO, Fail} () :=
  let board := IO.readAll() |> Board.parse
  IO.print "Part 1: ${solvePart1 board}"
