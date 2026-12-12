--| Day 9's tests: the examples from the puzzle and unit tests.
--
-- Kept apart from the program, so `stitchwort run Aoc.Year2024.Day09.main`
-- doesn't check them.

namespace Aoc.Year2024.Day09.Tests
import Aoc.Year2024.Day09 (..)
import Aoc.Year2024.Day09.Spec (..)
import Std (Fail, List, Result, Text)

def example: Text := "2333133121414131402"

def parsed (input: Text): Result DiskMap Text := Fail.toResult (() => parseDiskMap input)

--| The blocks as the puzzle draws them: a file block as its file's number,
--| free space as `.`.
def picture (disk: Disk): Text :=
  Text.joinWith (disk.blocks.map (block => block.id.map (id => "${id}") |> .getOrElse ".")) ""

--| The pictures after each of part 1's moves, until there are no gaps.
def movePictures (disk: Disk): List Text :=
  0 ..= disk.blocks.length |> .map (moves => picture { blocks = compactOneAtATime moves disk.blocks }) |> .dedupAdjacent

--| Both parts agree with the spec.
def agrees (input: Text): {Fail} Bool :=
  let diskMap := parseDiskMap input
  solvePart1 diskMap == part1 diskMap && solvePart2 diskMap == part2 diskMap

test "example, part 1" := solvePart1 (parseDiskMap example) == 1928
test "example, part 2" := solvePart2 (parseDiskMap example) == 2858
test "example, the blocks" := picture (parseDiskMap example).blocks == "00...111...2...333.44.5555.6666.777.888899"
test "small example, the blocks" := picture (parseDiskMap "12345").blocks == "0..111....22222"
test "90909, the blocks" := picture (parseDiskMap "90909").blocks == "000000000111111111222222222"

test "small example, part 1's moves" :=
  movePictures (parseDiskMap "12345").blocks
    == ["0..111....22222", "02.111....2222.", "022111....222..", "0221112...22...", "02211122..2....",
      "022111222......"]

test "example, part 1's last move" :=
  picture (parseDiskMap example).blocks.compact == "0099811188827773336446555566.............."

test "example, part 2's moves" :=
  let diskMap := parseDiskMap example
  [9, 8, 7, 6, 5, 4, 3, 2, 1, 0].scanLeft diskMap.blocks (disk id => disk.moveWholeFile id)
    |> .map picture
    |> .toList
    |> .dedupAdjacent
    == ["00...111...2...333.44.5555.6666.777.888899", "0099.111...2...333.44.5555.6666.777.8888..",
      "0099.1117772...333.44.5555.6666.....8888..", "0099.111777244.333....5555.6666.....8888..",
      "00992111777.44.333....5555.6666.....8888.."]

test "example, the checksum" := filesystemChecksum (parseDiskMap example).blocks.compact == 1928
test "small example" :=
  let diskMap := parseDiskMap "12345"
  (solvePart1 diskMap, solvePart2 diskMap) == (60, 132)
test "example, the spec agrees" := agrees example && agrees "12345"

test "parse" := parseDiskMap "12345\n" == ({ lengths = [1, 2, 3, 4, 5] }: DiskMap)
test "parse without a final line break" := parseDiskMap "2333" == ({ lengths = [2, 3, 3, 3] }: DiskMap)
test "nothing" := parsed "" == Err "line 1, column 1: expected a digit, got the end of the input"
test "a bad character" := parsed "12x3" == Err "line 1, column 3: expected a digit or the end of the line, got 'x'"
test "two lines" := parsed "12\n34\n" == Err "line 2, column 1: expected the end of the input, got '3'"

test "one file" :=
  let diskMap := parseDiskMap "3"
  (picture diskMap.blocks.compact, solvePart1 diskMap) == ("000", 0) && agrees "3"
test "no free space" :=
  let diskMap := parseDiskMap "90909"
  solvePart1 diskMap == solvePart2 diskMap && agrees "90909"
test "free space at the end" := picture (parseDiskMap "1919").blocks.compact == "01.................." && agrees "1919"
test "a file that fits exactly" :=
  picture (let diskMap: DiskMap := { lengths = [1, 2, 1, 1, 2] }; diskMap.blocks.compactWholeFiles diskMap) == "0221..."
test "a file too big for any span stays" :=
  picture (let diskMap: DiskMap := { lengths = [1, 1, 3] }; diskMap.blocks.compactWholeFiles diskMap) == "0.111"
    && agrees "113"
test "a file only moves left" :=
  picture (let diskMap: DiskMap := { lengths = [2, 0, 1, 3, 1] }; diskMap.blocks.compactWholeFiles diskMap) == "0012..."
    && agrees "20131"
test "free space after a file isn't used" := agrees "21212"
test "a file of length 0" := agrees "101" && agrees "11023"
test "free spans either side of a file of length 0 join" :=
  picture (let diskMap: DiskMap := { lengths = [1, 1, 0, 2, 3] }; diskMap.blocks.compactWholeFiles diskMap) == "0222..."
    && solvePart2 (parseDiskMap "11023") == 12
test "more examples agree with the spec" :=
  ["2333133121414131402", "1010101010101010101", "9999999", "123456789", "987654321", "11111111111", "31415926535"].all
      agrees

test "the checksum skips free space" := Disk.checksum { blocks = [FileBlock 1, Free, FileBlock 2] } == 0 * 1 + 2 * 2
