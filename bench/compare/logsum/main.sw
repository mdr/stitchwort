-- A log of N lines (`time level key=value ...`, one to three pairs a line) is
-- made at run time by a Park-Miller generator (seed 42), split into lines and
-- words, and totalled per key and level. The report, one aligned row for each
-- key and level, largest total first, is printed with the 64-bit FNV-1a hash
-- of its text. The argument is N (default 300000).
import Std (Fail, IO, List, Map, Nat, Text)

def levelName (draw: Nat): Text := match draw % 4 with
  | 0 => "DEBUG"
  | 1 => "INFO"
  | 2 => "WARN"
  | _ => "ERROR"

def nextDraw (seed: Nat): Nat := seed * 48271 % 2147483647

--| `count` more `key=value` pairs put after `line`, with the seed left over.
def addPairs (seed: Nat) (line: Text): Nat → (Text, Nat)
  | Zero => (line, seed)
  | Succ count =>
    let key := nextDraw seed
    let value := nextDraw key
    addPairs value "${line} k${key % 500}=${value % 1000}" count

--| Lines `time` onwards, `left` of them, put in front of `newestFirst`.
def generate (seed time: Nat) (newestFirst: List Text): Nat → List Text
  | Zero => newestFirst
  | Succ left =>
    let level := nextDraw seed
    let pairs := nextDraw level
    let (line, seed) := addPairs pairs "${time} ${levelName level}" (1 + pairs % 3)
    generate seed (time + 1) [line, ..newestFirst] left

type Totals = { total: Nat, count: Nat }

def Totals.add (a b: Totals): Totals := { total = a.total + b.total, count = a.count + b.count }

type Sums = Map (Text, Text) Totals

def addPair (level: Text) (sums: Sums) (pair: Text): Sums := match (pair.split '=').toList with
  | [key, value] => sums.insertWith (key, level) { total = value.toNat.getOrElse 0, count = 1 } Totals.add
  | _ => sums

def addLine (sums: Sums) (line: Text): Sums := match line.words with
  | [_, level, ..pairs] => pairs.foldLeft sums (addPair level)
  | _ => sums

type Row = { key: Text, level: Text, totals: Totals }

--| Largest total first, then by key and level.
def Row.order (a b: Row): Ordering := match Ord.compare b.totals.total a.totals.total with
  | Equal => Ord.compare (a.key, a.level) (b.key, b.level)
  | other => other

def Row.line (row: Row): Text :=
  let key := row.key.padRight 6 ' '
  let level := row.level.padRight 6 ' '
  let total := "${row.totals.total}".padLeft 10 ' '
  let count := "${row.totals.count}".padLeft 8 ' '
  "${key}${level}${total}${count}"

def report (log: Text): Text :=
  let sums := log.lines.foldLeft (Map.empty: Sums) addLine
  let rows := sums.toList.map (match | ((key, level), totals) => ({ key, level, totals }: Row))
  (rows.sortBy Row.order).map Row.line |>.joinWith "\n"

def hashStep (hash: Nat) (char: Char): Nat := Nat.xor hash char.toNat * 1099511628211 % 18446744073709551616

def fnv1a (text: Text): Nat := text.toList.foldLeft 14695981039346656037 hashStep

def main(): {IO, Fail} () :=
  let count := match IO.args() with
    | [] => 300000
    | [text] => Fail.need text.toNat "expected no arguments, or a number of lines"
    | _ => Fail.fail "expected no arguments, or a number of lines"
  let log := (generate 42 0 [] count).reverse.joinWith "\n"
  let summary := report log
  IO.print summary
  IO.print "hash ${fnv1a summary}"
