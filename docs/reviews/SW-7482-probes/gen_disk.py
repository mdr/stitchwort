"""gen_disk.py OUT: writes the disk ladder into the folder OUT, each file made from
aoc/src/Aoc/Year2024/Day09/Day09.sw with pieces of ../SW-7470-probes/disk-plain.sw put in:
  disk-d0.sw  the day as it is, as one file
  disk-d1.sw  d0 with part 2's search as a fold over the map (no lists)
  disk-d2.sw  d1 with part 1 on arrays
  disk-d3.sw  d2 with part 2's layout, moves and checksum as plain loops
  disk-d4.sw  d3 with the digits read by a loop, not Std.Parse (this is disk-plain's program)
  disk-e2.sw  d0 with part 1 on arrays only (the order check for d2)
  disk-f1.sw  d0 with only the checksum's running pair replaced by two accumulators"""
import os, sys
W = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")) + "/"
OUT = sys.argv[1]
nat = open(W + "aoc/src/Aoc/Year2024/Day09/Day09.sw").read()
nat = "\n".join(l for l in nat.split("\n") if not l.startswith("--|") and not l.startswith("namespace "))
nat = nat.replace("import Std (Fail,", "import Std (Array, Fail,")
def sub(text, start, end, new):
    a = text.index(start); assert text.count(start) == 1, start
    b = text.index(end, a); return text[:a] + new + text[b:]
FOLD = '''def better (length: Nat) (best: Option Span) (spanLength: Nat) (starts: Set Nat): Option Span :=
  if length <= spanLength then
    match starts.min with
      | None => best
      | Some start =>
        match best with
          | None => Some { start, length = spanLength }
          | Some current => if start < current.start then Some { start, length = spanLength } else best
  else best

def FreeSpace.leftmostFit (free: FreeSpace) (length before: Nat): Option Span :=
  free.foldLeft (None: Option Span) (better length) |> .filter (.start < before)

'''
P1 = '''def total: List Nat → Nat → Nat
  | [], sum => sum
  | [length, ..rest], sum => total rest (sum + length)

def fill: (count: Nat) → (at: Nat) → (block: Block) → Array Block → Array Block
  | Zero, at, block, disk => disk
  | Succ count, at, block, disk => fill count (at + 1) block (disk.set at block)

def fillFiles: (count: Nat) → (at: Nat) → (id: Nat) → Array Nat → Array Nat
  | Zero, at, id, files => files
  | Succ count, at, id, files => fillFiles count (at + 1) id (files.set at id)

def blocksOf: List Nat → (id: Nat) → (at: Nat) → Array Block → Array Block
  | [], id, at, disk => disk
  | [file], id, at, disk => fill file at (FileBlock id) disk
  | [file, free, ..rest], id, at, disk => blocksOf rest (id + 1) (at + file + free) (fill file at (FileBlock id) disk)

def fileIds: List Nat → (id: Nat) → (at: Nat) → Array Nat → (Nat, Array Nat)
  | [], id, at, files => (at, files)
  | [file], id, at, files => (at + file, fillFiles file at id files)
  | [file, free, ..rest], id, at, files => fileIds rest (id + 1) (at + file) (fillFiles file at id files)

def compactSum: (left: Nat) → (index: Nat) → (moving: Nat) → (sum: Nat) → Array Block → Array Nat → Nat
  | Zero, index, moving, sum, disk, files => sum
  | Succ left, index, moving, sum, disk, files =>
    match disk.getOr index Free with
      | FileBlock id => compactSum left (index + 1) moving (sum + index * id) disk files
      | Free => compactSum left (index + 1) (moving - 1) (sum + index * files.getOr (moving - 1) 0) disk files

def solvePart1 (diskMap: DiskMap): Nat :=
  let lengths := diskMap.lengths
  let size := total lengths 0
  let disk := blocksOf lengths 0 0 (Array.replicate size Free)
  match fileIds lengths 0 0 (Array.replicate size 0) with | (count, files) => compactSum count 0 count 0 disk files

'''
plain = open(W + "docs/reviews/SW-7470-probes/disk-plain.sw").read()
def cut(text, start, end):
    a = text.index(start); b = text.index(end, a); return text[a:b]
P2 = (cut(plain, "-- The files, last first", "def solvePart2").replace("(add free span)", "(free.add span)")
      .replace("match leftmostFit free", "match free.leftmostFit")
      .replace("(add (free.removeIn span.length span.start) left)", "(free.remove span |> .add left)")
      .replace("def checksum:", "def checksumFrom:").replace("=> checksum left", "=> checksumFrom left").replace("(checksum file", "(checksumFrom file")
      + '''def solvePart2 (diskMap: DiskMap): Nat := match layout diskMap.lengths 0 0 [] [] with
  | (files, spans) => moveAll files (addAll spans Map.empty) 0
''')
PARSE = '''def digitsOf: List Char → List Nat
  | [] => []
  | [char, ..rest] => if char.toNat < 48 then digitsOf rest else [char.toNat - 48, ..digitsOf rest]

def parseDiskMap (input: Text): {Fail} DiskMap := { lengths = digitsOf input.toList }

'''
d0 = nat
d1 = sub(d0, "def FreeSpace.leftmostFit", "def FreeSpace.moveFile", FOLD)
d2 = sub(d1, "def solvePart1", "type Span", P1)
d3 = sub(d2, "def compactFiles", "ZZZ" if False else "def File.checksum", "")
d3 = d3[:d3.index("def File.checksum")] + P2
d4 = sub(d3, "def parseDiskMap", "def blocksFrom", PARSE)
# single-step variants from the natural program, for the order check
e2 = sub(d0, "def solvePart1", "type Span", P1)
old = "def Disk.checksum (disk: Disk): Nat := (disk.blocks.foldLeft (0, 0) Disk.checksumStep).fst\n"
assert d0.count(old) == 1
f1 = d0.replace(old, '''def checksumGo: List Block → (sum: Nat) → (at: Nat) → Nat
  | [], sum, at => sum
  | [block, ..rest], sum, at => checksumGo rest (sum + at * block.idOr 0) (at + 1)

def Disk.checksum (disk: Disk): Nat := checksumGo disk.blocks 0 0
''')
for name, text in dict(d0=d0, d1=d1, d2=d2, d3=d3, d4=d4, e2=e2, f1=f1).items():
    open(os.path.join(OUT, f"disk-{name}.sw"), "w").write(text)
