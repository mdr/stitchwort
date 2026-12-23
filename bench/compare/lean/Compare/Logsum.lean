import Std.Data.TreeMap

-- A log of N lines (`time level key=value ...`, one to three pairs a line) is
-- made at run time by a Park-Miller generator (seed 42), split into lines and
-- words, and totalled per key and level. The report, one aligned row for each
-- key and level, largest total first, is printed with the 64-bit FNV-1a hash
-- of its text. The argument is N (default 300000).
--
-- Idioms: `String.split`, which gives an iterator over slices, and
-- `Slice.toNat?` (lean-lang.org/doc/reference/latest/, "Strings"); an ordered
-- `Std.TreeMap` keyed by a pair under its lexicographic order ("Maps and
-- Sets"); `for` with `let mut` ("Functors, Monads and do-Notation");
-- `List.mergeSort` ("Linked Lists"). Updating with `alter` took about 10%
-- fewer cycles here than `getD` then `insert`.

def levelName (draw : Nat) : String :=
  match draw % 4 with
  | 0 => "DEBUG"
  | 1 => "INFO"
  | 2 => "WARN"
  | _ => "ERROR"

def nextDraw (seed : Nat) : Nat := seed * 48271 % 2147483647

def generate (count : Nat) : String := Id.run do
  let mut seed := 42
  let mut lines : Array String := Array.emptyWithCapacity count
  for time in [0:count] do
    let level := nextDraw seed
    let pairs := nextDraw level
    seed := pairs
    let mut line := s!"{time} {levelName level}"
    for _ in [0:1 + pairs % 3] do
      let key := nextDraw seed
      let value := nextDraw key
      seed := value
      line := line ++ s!" k{key % 500}={value % 1000}"
    lines := lines.push line
  return "\n".intercalate lines.toList

structure Totals where
  total : Nat := 0
  count : Nat := 0

abbrev pairCompare : String × String → String × String → Ordering :=
  (lexOrd : Ord (String × String)).compare

abbrev Sums := Std.TreeMap (String × String) Totals pairCompare

def addLine (sums : Sums) (line : String.Slice) : Sums := Id.run do
  match (line.split ' ').toList with
  | _ :: level :: pairs =>
    let level := level.copy
    let mut sums := sums
    for pair in pairs do
      match (pair.split '=').toList with
      | [key, value] =>
        let value := value.toNat?.getD 0
        sums := sums.alter (key.copy, level) fun old =>
          let old := old.getD {}
          some { total := old.total + value, count := old.count + 1 }
      | _ => pure ()
    return sums
  | _ => return sums

structure Row where
  key : String
  level : String
  totals : Totals

-- Largest total first, then by key and level.
def Row.before (a b : Row) : Bool :=
  if a.totals.total != b.totals.total then a.totals.total > b.totals.total
  else pairCompare (a.key, a.level) (b.key, b.level) != .gt

def padRight (s : String) (width : Nat) : String := s.pushn ' ' (width - s.length)

def padLeft (s : String) (width : Nat) : String := "".pushn ' ' (width - s.length) ++ s

def Row.line (row : Row) : String :=
  padRight row.key 6 ++ padRight row.level 6 ++ padLeft (toString row.totals.total) 10
    ++ padLeft (toString row.totals.count) 8

def report (log : String) : String := Id.run do
  let mut sums : Sums := {}
  for line in log.split '\n' do
    sums := addLine sums line
  let rows := sums.toList.map fun ((key, level), totals) => ({ key, level, totals } : Row)
  return "\n".intercalate ((rows.mergeSort Row.before).map Row.line)

def fnv1a (text : String) : Nat :=
  text.foldl (fun hash char => (hash ^^^ char.toNat) * 1099511628211 % 18446744073709551616)
    14695981039346656037

def main (args : List String) : IO Unit := do
  let count := match args with
    | [text] => text.toNat!
    | _ => 300000
  let summary := report (generate count)
  IO.println summary
  IO.println s!"hash {fnv1a summary}"
