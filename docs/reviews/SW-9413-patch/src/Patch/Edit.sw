-- Edit scripts between two lists, and how they are found.
namespace Patch
import Std (DecEq, List, Nat)

type Edit (a: Type) = | Keep (item: a) | Delete (item: a) | Insert (item: a)

def Edit.map (edit: Edit a) (f: a → b): Edit b := match edit with
  | Keep x => Keep (f x)
  | Delete x => Delete (f x)
  | Insert x => Insert (f x)

def Edit.isKeep: Edit a → Bool := matches | Keep _

--| What the script expects to find: the kept and the deleted items.
def oldSide: List (Edit a) → List a
  | [] => []
  | [Keep x, ..rest] | [Delete x, ..rest] => [x, ..oldSide rest]
  | [Insert _, ..rest] => oldSide rest

--| What the script leaves: the kept and the inserted items.
def newSide: List (Edit a) → List a
  | [] => []
  | [Keep x, ..rest] | [Insert x, ..rest] => [x, ..newSide rest]
  | [Delete _, ..rest] => newSide rest

def keptItems: List (Edit a) → List a
  | [] => []
  | [Keep x, ..rest] => [x, ..keptItems rest]
  | [Delete _, ..rest] | [Insert _, ..rest] => keptItems rest

def reverseEdit: Edit a → Edit a
  | Keep x => Keep x
  | Delete x => Insert x
  | Insert x => Delete x

def reverseEdits (edits: List (Edit a)): List (Edit a) := edits.map reverseEdit

--| Why a script can't be applied: the item it expected, and what was there
--| (`None` at the end of the list).
type Mismatch (a: Type) = { at: Nat, expected: a, found: Option a }

--| Runs a script from the start of `items`: what it makes, and the items after
--| the part it covers. `at` is the position of the first item, for messages.
def runEdits [auto eq: DecEq a] (at: Nat) (edits: List (Edit a)) (items: List a):
    Result (List a, List a) (Mismatch a) :=
  match edits, items with
    | [], rest => Ok ([], rest)
    | [Insert x, ..more], rest => (runEdits at more rest).map ((made, left) => ([x, ..made], left))
    | [Keep x | Delete x, .._], [] => Err { at, expected = x, found = None }
    | [Keep x, ..more], [y, ..rest] =>
      if x = y then (runEdits (at + 1) more rest).map ((made, left) => ([x, ..made], left))
      else Err { at, expected = x, found = Some y }
    | [Delete x, ..more], [y, ..rest] =>
      if x = y then runEdits (at + 1) more rest else Err { at, expected = x, found = Some y }

--| Applies a script that covers the whole list.
def applyEdits [auto eq: DecEq a] (edits: List (Edit a)) (items: List a): Option (List a) :=
  match runEdits 1 edits items with
    | Ok (made, []) => Some made
    | _ => None

--| A script with the number of items it keeps.
type Scored (a: Type) = { kept: Nat, edits: List (Edit a) }

def Scored.keep (rest: Scored a) (x: a): Scored a := { kept = rest.kept + 1, edits = [Keep x, ..rest.edits] }
def Scored.delete (rest: Scored a) (x: a): Scored a := { rest | edits = [Delete x, ..rest.edits] }
def Scored.insert (rest: Scored a) (x: a): Scored a := { rest | edits = [Insert x, ..rest.edits] }

--| The one that keeps more; the first of two that keep the same.
def Scored.better (first second: Scored a): Scored a := if second.kept ≤ first.kept then first else second

--| The specification: a longest common subsequence by plain recursion, as a
--| script. It takes exponential time.
def plainScored [auto eq: DecEq a] (old new: List a): Scored a := match old, new with
  | [], [] => { kept = 0, edits = [] }
  | [], [y, ..ys] => (plainScored [] ys).insert y
  | [x, ..xs], [] => (plainScored xs []).delete x
  | [x, ..xs], [y, ..ys] =>
    if x = y then (plainScored xs ys).keep x
    else ((plainScored xs [y, ..ys]).delete x).better ((plainScored [x, ..xs] ys).insert y)

def plainDiff [auto eq: DecEq a] (old new: List a): List (Edit a) := (plainScored old new).edits

--| A row of the table: for one suffix of `old`, the best script to each suffix
--| of `new`, the longest first.
type Row (a: Type) =
  | Last (cell: Scored a)
  | More (cell: Scored a) (shorter: Row a)

def Row.first: Row a → Scored a
  | Last cell => cell
  | More cell _ => cell

--| The row for `[]`.
def bottomRow: List a → Row a
  | [] => Last { kept = 0, edits = [] }
  | [y, ..ys] =>
    let shorter := bottomRow ys
    More (shorter.first.insert y) shorter

--| The row for `[x, ..xs]`, from the row for `xs` below it.
def rowAbove [auto eq: DecEq a] (x: a) (new: List a) (below: Row a): Row a := match new, below with
  | [y, ..ys], More down shorter =>
    let right := rowAbove x ys shorter
    More (if x = y then shorter.first.keep x else (down.delete x).better (right.first.insert y)) right
  | _, row => Last (row.first.delete x)

def table [auto eq: DecEq a] (old new: List a): Row a := match old with
  | [] => bottomRow new
  | [x, ..xs] => rowAbove x new (table xs new)

--| The edits from `old` to `new` that keep the most, in time and space
--| `old.length * new.length`.
def diff [auto eq: DecEq a] (old new: List a): List (Edit a) := (table old new).first.edits
