-- disk-plain.sw with one change: a set of starts is taken out of the map (an
-- empty one put in its place) before it is changed, so it isn't shared and its
-- cells are reused. `Map.alter`, which `insertIn` and `removeIn` use, changes
-- it while the map still holds it, which copies the path. (SW-7470)
--
-- 2024 day 9 written as bench/compare/lean/Compare/Disk.lean is, as far as a
-- plain Stitchwort program can be: the digits read by a loop, part 1's blocks
-- and files in arrays walked by index, part 2's search a fold over the map of
-- free spans, and the checksum a loop over offsets. Same input and answers as
-- `Aoc.Year2024.Day09.main`. (SW-7470: splits disk's gap to Lean into "a
-- different program" and "the same program compiled by us".)
import Std (Array, Fail, IO, List, Map, Nat, Option, Set, Text)

type Block = | Free | FileBlock (id: Nat)

def digits: List Char → List Nat
  | [] => []
  | [char, ..rest] => if char.toNat < 48 then digits rest else [char.toNat - 48, ..digits rest]

def total: List Nat → Nat → Nat
  | [], sum => sum
  | [length, ..rest], sum => total rest (sum + length)

def fill: (count: Nat) → (at: Nat) → (block: Block) → Array Block → Array Block
  | Zero, at, block, disk => disk
  | Succ count, at, block, disk => fill count (at + 1) block (disk.set at block)

def fillFiles: (count: Nat) → (at: Nat) → (id: Nat) → Array Nat → Array Nat
  | Zero, at, id, files => files
  | Succ count, at, id, files => fillFiles count (at + 1) id (files.set at id)

def blocks: List Nat → (id: Nat) → (at: Nat) → Array Block → Array Block
  | [], id, at, disk => disk
  | [file], id, at, disk => fill file at (FileBlock id) disk
  | [file, free, ..rest], id, at, disk => blocks rest (id + 1) (at + file + free) (fill file at (FileBlock id) disk)

def fileIds: List Nat → (id: Nat) → (at: Nat) → Array Nat → (Nat, Array Nat)
  | [], id, at, files => (at, files)
  | [file], id, at, files => (at + file, fillFiles file at id files)
  | [file, free, ..rest], id, at, files => fileIds rest (id + 1) (at + file) (fillFiles file at id files)

def compact: (left: Nat) → (index: Nat) → (moving: Nat) → (sum: Nat) → Array Block → Array Nat → Nat
  | Zero, index, moving, sum, disk, files => sum
  | Succ left, index, moving, sum, disk, files =>
    match disk.getOr index Free with
      | FileBlock id => compact left (index + 1) moving (sum + index * id) disk files
      | Free => compact left (index + 1) (moving - 1) (sum + index * files.getOr (moving - 1) 0) disk files

def solvePart1 (lengths: List Nat): Nat :=
  let size := total lengths 0
  let disk := blocks lengths 0 0 (Array.replicate size Free)
  match fileIds lengths 0 0 (Array.replicate size 0) with | (count, files) => compact count 0 count 0 disk files

type Span = { start: Nat, length: Nat }

type File = { id: Nat, span: Span }

def FreeSpace: Type := Map Nat (Set Nat)

def add (free: FreeSpace) (span: Span): FreeSpace :=
  if span.length == 0 then free
  else
    let starts := free.getOr span.length Set.empty
    (free.insert span.length Set.empty).insert span.length (starts.insert span.start)

def remove (free: FreeSpace) (span: Span): FreeSpace :=
  let starts := free.getOr span.length Set.empty
  let left := (free.insert span.length Set.empty, starts.remove span.start)
  if left.snd.isEmpty then left.fst.remove span.length else left.fst.insert span.length left.snd

def better (length: Nat) (best: Option Span) (spanLength: Nat) (starts: Set Nat): Option Span :=
  if length <= spanLength then
    match starts.min with
      | None => best
      | Some start =>
        match best with
          | None => Some { start, length = spanLength }
          | Some current => if start < current.start then Some { start, length = spanLength } else best
  else best

def leftmostFit (free: FreeSpace) (length before: Nat): Option Span :=
  match free.foldLeft (None: Option Span) (better length) with
    | None => None
    | Some span => if span.start < before then Some span else None

-- The files, last first, and the free spans with touching ones joined, last first.
def layout: List Nat → (id: Nat) → (at: Nat) → List File → List Span → (List File, List Span)
  | [], id, at, files, spans => (files, spans)
  | [file], id, at, files, spans => ([{ id, span = { start = at, length = file } }, ..files], spans)
  | [file, free, ..rest], id, at, files, spans =>
    let spans' := match spans with
      | [last, ..others] =>
        if last.start + last.length == at + file then [{ start = last.start, length = last.length + free }, ..others]
        else [{ start = at + file, length = free }, ..spans]
      | [] => [{ start = at + file, length = free }]
    layout rest (id + 1) (at + file + free) [{ id, span = { start = at, length = file } }, ..files] spans'

def addAll: List Span → FreeSpace → FreeSpace
  | [], free => free
  | [span, ..rest], free => addAll rest (add free span)

def checksum: (left: Nat) → (at: Nat) → (id: Nat) → (sum: Nat) → Nat
  | Zero, at, id, sum => sum
  | Succ left, at, id, sum => checksum left (at + 1) id (sum + at * id)

def moveAll: List File → FreeSpace → Nat → Nat
  | [], free, sum => sum
  | [file, ..rest], free, sum =>
    match leftmostFit free file.span.length file.span.start with
      | None => moveAll rest free (checksum file.span.length file.span.start file.id sum)
      | Some span =>
        let left: Span := { start = span.start + file.span.length, length = span.length - file.span.length }
        moveAll rest (add (remove free span) left) (checksum file.span.length span.start file.id sum)

def solvePart2 (lengths: List Nat): Nat := match layout lengths 0 0 [] [] with
  | (files, spans) => moveAll files (addAll spans Map.empty) 0

def main(): {IO, Fail} () :=
  let lengths := digits IO.readAll().toList
  IO.print "Part 1: ${solvePart1 lengths}"
  IO.print "Part 2: ${solvePart2 lengths}"
