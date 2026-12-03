--| Day 3's tests: the examples from the puzzle.

namespace Aoc.Year2026.Day03.Tests
import Aoc.Year2026.Day03 (..)
import Std (Text)

--| Maps with one square each.
def oneCorners: Text := "#...#\n.....\n.....\n.....\n#...#\n"
def oneOffset: Text := ".#..#\n.....\n.....\n.#..#\n.....\n"
def oneSmall: Text := ".....\n.....\n.##..\n.##..\n.....\n"
def oneAmongMany: Text := "#.###\n.##.#\n##.##\n.#.#.\n.##.#\n"

--| Maps with two squares each.
def twoNested: Text := "#..#\n.##.\n.##.\n#..#\n"
def twoSharingCorner: Text := "#...#\n.....\n..#.#\n.....\n#.#.#\n"
def twoApart: Text := "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#\n"
def twoSmall: Text := ".##..\n.##.#\n.....\n#.##.\n..##.\n"

--| Five squares: four small and one large.
def fiveLattice: Text := "#.#.#\n.....\n#.#.#\n.....\n#.#.#\n"

--| Thirty squares: every tree.
def thirtyFull: Text := "#####\n#####\n#####\n#####\n#####\n"
