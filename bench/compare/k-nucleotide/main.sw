-- The Benchmarks Game's k-nucleotide, written from its description: count
-- every k-mer of a DNA text, for k = 1, 2, 3, 4, 6, 12 and 18. The text is
-- made at run time by a Park-Miller generator (seed 42; the base is the draw
-- modulo 4). Prints every count for k = 1 and 2, and for the longer k the
-- number of different k-mers and the commonest (the first of them in order).
-- The argument is the number of bases.
import Std (Fail, IO, List, Map, Nat, Text)

def baseFor (draw: Nat): Char := match draw % 4 with
  | 0 => 'A'
  | 1 => 'C'
  | 2 => 'G'
  | _ => 'T'

--| `count` more bases from `seed`, put in front of `newestFirst`.
def generate (seed: Nat) (newestFirst: List Char): Nat → List Char
  | Zero => newestFirst
  | Succ count =>
    let draw := seed * 48271 % 2147483647
    generate draw [baseFor draw, ..newestFirst] count

--| Counts the k-mers that start at each of the next `left` positions of `rest`.
def countFrom (k: Nat) (rest: Text) (counts: Map Text Nat): Nat → Map Text Nat
  | Zero => counts
  | Succ left => countFrom k (rest.drop 1) (counts.insertWith (rest.take k) 1 Nat.add) left

def countKmers (dna: Text) (length k: Nat): Map Text Nat := countFrom k dna Map.empty (length + 1 - k)

type Best = { kmer: Text, count: Nat }

def commonest (counts: Map Text Nat): Best := counts.foldLeft ({ kmer = "", count = 0 }: Best) (best kmer count =>
  if count > best.count then { kmer, count } else best)

def printAll (dna: Text) (length k: Nat): {IO} () :=
  (countKmers dna length k).foldLeft () (_ kmer count => IO.print "${kmer} ${count}")

def printSummary (dna: Text) (length k: Nat): {IO} () :=
  let counts := countKmers dna length k
  let best := commonest counts
  IO.print "${k}: ${counts.size} different, ${best.kmer} ${best.count} times"

def main(): {IO, Fail} () :=
  let length := match IO.args() with
    | [] => 1000000
    | [text] => Fail.need text.toNat "expected no arguments, or a length"
    | _ => Fail.fail "expected no arguments, or a length"
  let dna := Text.fromList (generate 42 [] length).reverse
  [1, 2].forEach (printAll dna length)
  [3, 4, 6, 12, 18].forEach (printSummary dna length)
