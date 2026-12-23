import Std.Data.HashMap

-- `k-nucleotide` (KNucleotide.lean) on `Std.HashMap`, the map a Lean
-- programmer would likely count with. Stitchwort has no hash map, so its side
-- is the same program as for the tree pair: the two structures differ in kind.
--
-- Idioms: `Std.HashMap` with `alter` and `fold` (lean-lang.org/doc/reference/
-- latest/, "Maps and Sets"). A hash map has no order, so the commonest k-mer
-- breaks ties by comparing keys, and the printed counts are sorted
-- (`List.mergeSort`, "Linked Lists").

def generate (length : Nat) : String :=
  let step := fun _ _ (seed, dna) =>
    let draw := seed * 48271 % 2147483647
    (draw, dna.push (if draw % 4 == 0 then 'A' else if draw % 4 == 1 then 'C'
      else if draw % 4 == 2 then 'G' else 'T'))
  (Nat.fold length step (42, "")).2

abbrev Counts := Std.HashMap String Nat

def countKmers (dna : String) (length k : Nat) : Counts :=
  Nat.fold (length + 1 - k) (fun start _ counts =>
    counts.alter (String.Pos.Raw.extract dna ⟨start⟩ ⟨start + k⟩)
      (fun found => some (found.getD 0 + 1))) {}

structure Best where
  kmer : String := ""
  count : Nat := 0

def commonest (counts : Counts) : Best :=
  counts.fold (fun best kmer count =>
    if count > best.count || (count == best.count && kmer < best.kmer) then { kmer, count }
    else best) {}

def main (args : List String) : IO Unit := do
  let length := match args with
    | [text] => text.toNat!
    | _ => 1000000
  let dna := generate length
  for k in [1, 2] do
    for (kmer, count) in (countKmers dna length k).toList.mergeSort (fun a b => a.1 ≤ b.1) do
      IO.println s!"{kmer} {count}"
  for k in [3, 4, 6, 12, 18] do
    let counts := countKmers dna length k
    let best := commonest counts
    IO.println s!"{k}: {counts.size} different, {best.kmer} {best.count} times"
