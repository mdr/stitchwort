import Std.Data.TreeMap

-- The Benchmarks Game's k-nucleotide, written from its description: count
-- every k-mer of a DNA text, for k = 1, 2, 3, 4, 6, 12 and 18. The text is
-- made at run time by a Park-Miller generator (seed 42; the base is the draw
-- modulo 4). Prints every count for k = 1 and 2, and for the longer k the
-- number of different k-mers and the commonest (the first of them in order).
-- The argument is the number of bases.
--
-- Idioms: `Std.TreeMap`, the ordered map, with `getD`, `insert` and `foldl`
-- (lean-lang.org/doc/reference/latest/, "Maps and Sets"); a string built by
-- `push` and cut by byte position, which for ASCII is the character position
-- ("Strings"); `Nat.fold` for a loop with an accumulator. Counting with `alter`
-- instead took about 1.7 times as many cycles.

def generate (length : Nat) : String :=
  let step := fun _ _ (seed, dna) =>
    let draw := seed * 48271 % 2147483647
    (draw, dna.push (if draw % 4 == 0 then 'A' else if draw % 4 == 1 then 'C'
      else if draw % 4 == 2 then 'G' else 'T'))
  (Nat.fold length step (42, "")).2

abbrev Counts := Std.TreeMap String Nat

def countKmers (dna : String) (length k : Nat) : Counts :=
  Nat.fold (length + 1 - k) (fun start _ counts =>
    let kmer := String.Pos.Raw.extract dna ⟨start⟩ ⟨start + k⟩
    counts.insert kmer (counts.getD kmer 0 + 1)) {}

structure Best where
  kmer : String := ""
  count : Nat := 0

def commonest (counts : Counts) : Best :=
  counts.foldl (fun best kmer count => if count > best.count then { kmer, count } else best) {}

def main (args : List String) : IO Unit := do
  let length := match args with
    | [text] => text.toNat!
    | _ => 1000000
  let dna := generate length
  for k in [1, 2] do
    for (kmer, count) in countKmers dna length k do
      IO.println s!"{kmer} {count}"
  for k in [3, 4, 6, 12, 18] do
    let counts := countKmers dna length k
    let best := commonest counts
    IO.println s!"{k}: {counts.size} different, {best.kmer} {best.count} times"
