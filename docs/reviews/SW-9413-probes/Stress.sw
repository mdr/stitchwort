-- Copy into SW-9413-patch/src/Patch with a `namespace` line to run it.
-- 3,000 random texts of awkward characters: diff, print, read and apply, both
-- ways; the sum over all printed patches must be the same on every runner.
import Patch (..)
import Std (IO, List, Nat, Text)

def alphabet: List Char :=
  ['\n', '\n', '\n', 'a', 'b', '\r', ' ', '-', '+', '@', '\u{1F600}', '\u{E9}', '\u{FFFF}', '\u{0}']

def next (seed: Nat): Nat := (seed * 1103515245 + 12345) % 2147483648

def randomChars (seed size: Nat): List Char := match size with
  | Zero => []
  | Succ rest => [(alphabet.get ((seed / 65536) % 14)).getOrElse '?', ..randomChars (next seed) rest]

def weigh (text: Text): Nat := text.toList.foldLeft 7 (sum c => (sum * 1114112 + c.toNat) % 1000000007)

def round (seed: Nat): (Nat, Bool) :=
  let old := Text.fromList (randomChars seed (seed % 23))
  let new := Text.fromList (randomChars (next (seed + 99)) (seed % 19))
  let patch := printPatch (diffTexts old new)
  (weigh patch, applyText patch old == Ok new ∧ unapplyText patch new == Ok old)

def main(): {IO} () :=
  let rounds := (List.range 0 3000).map round
  IO.write "${rounds.foldLeft 0 (sum (weight, _) => (sum * 31 + weight) % 1000000007)} ${rounds.all .snd}\n"
