-- Copy into SW-9413-patch/src/Patch with a `namespace` line to run it.
-- 2,000 printed patches with one character dropped, doubled or replaced, read
-- and applied; and the merges of random texts: one sum for every runner.
import Patch (..)
import Std (IO, List, Nat, Text)

def alphabet: List Char := ['\n', '\n', '\n', 'a', 'b', '\r', ' ', '-', '+', '@', '\u{1F600}', '\u{E9}', '0', '9', ',']

def next (seed: Nat): Nat := (seed * 1103515245 + 12345) % 2147483648

def pick (seed: Nat): Char := (alphabet.get ((seed / 65536) % 15)).getOrElse '?'

def randomChars (seed size: Nat): List Char := match size with
  | Zero => []
  | Succ rest => [pick seed, ..randomChars (next seed) rest]

def mangle (seed: Nat) (text: Text): Text :=
  let at := (seed / 256) % (text.length + 1)
  let (before, after) := (text.take at, text.drop at)
  match seed % 3 with
    | 0 => before ++ after.drop 1
    | 1 => before ++ Text.fromList [pick seed] ++ after
    | _ => before ++ Text.fromList [pick seed] ++ after.drop 1

def weigh (text: Text): Nat := text.toList.foldLeft 7 (sum c => (sum * 1114112 + c.toNat) % 1000000007)

def outcome: Result Text Text → (Nat, Nat)
  | Ok text => (1, weigh text)
  | Err why => (0, weigh why)

def round (seed: Nat): (Nat, Nat) :=
  let old := Text.fromList (randomChars seed (seed % 41))
  let new := Text.fromList (randomChars (next (seed + 99)) (seed % 37))
  let (fine, sum) := outcome (applyText (mangle (next (next (seed * 7919))) (printPatch (diffTexts old new))) old)
  let merged := textOf (printMerge (merge (piecesOf old) (piecesOf new) (piecesOf (mangle (next seed) old))))
  (fine, sum + weigh merged)

def main(): {IO} () :=
  let rounds := (List.range 0 2000).map round
  IO.print "${rounds.foldLeft 0 (sum (_, weight) => (sum * 31 + weight) % 1000000007)} accepted ${rounds.sumBy .fst}"
