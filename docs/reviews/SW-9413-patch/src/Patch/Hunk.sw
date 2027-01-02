-- Hunks: the changed parts of a script with a few kept items around them.
namespace Patch
import Std (DecEq, List, Nat, Result)

--| A run of edits and where it starts, counted from 1, in the old list and in
--| the new one.
type Hunk (a: Type) = { oldStart: Nat, newStart: Nat, edits: List (Edit a) }

def Hunk.oldCount (hunk: Hunk a): Nat := (oldSide hunk.edits).length
def Hunk.newCount (hunk: Hunk a): Nat := (newSide hunk.edits).length

def Hunk.reverse (hunk: Hunk a): Hunk a :=
  { oldStart = hunk.newStart, newStart = hunk.oldStart, edits = reverseEdits hunk.edits }

def reverseHunks (hunks: List (Hunk a)): List (Hunk a) := hunks.map .reverse

--| For each edit, whether a change is at most `context` items before it.
def nearBefore (context left: Nat): List (Edit a) → List Bool
  | [] => []
  | [Keep _, ..rest] => [left > 0, ..nearBefore context (left - 1) rest]
  | [_, ..rest] => [True, ..nearBefore context context rest]

--| For each edit, how many kept items stand between it and the next change,
--| counted up to `context`; `context` also where no change follows.
def gapAfter (context: Nat): List (Edit a) → List Nat
  | [] => []
  | [Keep _, ..rest] =>
    let gaps := gapAfter context rest
    [Nat.min context (gaps.headOr context + 1), ..gaps]
  | [_, ..rest] => [0, ..gapAfter context rest]

--| The edits to print: the changes and `context` items on each side.
def shown (context: Nat) (edits: List (Edit a)): List Bool :=
  List.zipWith (nearBefore context 0 edits) (gapAfter (context + 1) edits) (before gap => before || gap <= context)

--| Cuts a script into hunks where `marks` says not to show an edit. `oldAt` and
--| `newAt` are the positions of the next item on each side. Each step gives the
--| edits that belong to a hunk still open at its left, then the whole hunks.
def cut (oldAt newAt: Nat) (edits: List (Edit a)) (marks: List Bool): (List (Edit a), List (Hunk a)) :=
  match edits, marks with
    | [edit, ..rest], [mark, ..marks] =>
      let (oldNext, newNext) := match edit with
        | Keep _ => (oldAt + 1, newAt + 1)
        | Delete _ => (oldAt + 1, newAt)
        | Insert _ => (oldAt, newAt + 1)
      let (joined, hunks) := cut oldNext newNext rest marks
      if mark then ([edit, ..joined], hunks) else ([], closeHunk oldNext newNext joined hunks)
    | _, _ => ([], [])

def closeHunk (oldAt newAt: Nat) (joined: List (Edit a)) (hunks: List (Hunk a)): List (Hunk a) :=
  if joined.isEmpty then hunks else [{ oldStart = oldAt, newStart = newAt, edits = joined }, ..hunks]

def hunksOf (context: Nat) (edits: List (Edit a)): List (Hunk a) :=
  let (joined, hunks) := cut 1 1 edits (shown context edits)
  closeHunk 1 1 joined hunks

--| Why a patch doesn't fit.
type Misfit (a: Type) =
  | Overlaps (hunk start atLeast: Nat)
  | PastEnd (hunk start length: Nat)
  | WrongNewStart (hunk start should: Nat)
  | Differs (hunk: Nat) (mismatch: Mismatch a)

--| Applies hunks to the items from position `oldAt` on. `newAt` is the position
--| the next item made will have, and `number` the next hunk's number.
def applyFrom [auto eq: DecEq a] (number oldAt newAt: Nat) (hunks: List (Hunk a)) (items: List a):
    Result (List a) (Misfit a) :=
  match hunks with
    | [] => Ok items
    | [hunk, ..rest] =>
      let skipped := hunk.oldStart - oldAt
      if hunk.oldStart < oldAt then Err (Overlaps number hunk.oldStart oldAt)
      else if items.length < skipped then Err (PastEnd number hunk.oldStart (oldAt + items.length - 1))
      else if hunk.newStart ≠ newAt + skipped then Err (WrongNewStart number hunk.newStart (newAt + skipped))
      else
        match runEdits hunk.oldStart hunk.edits (items.drop skipped) with
          | Err mismatch => Err (Differs number mismatch)
          | Ok (made, left) =>
            (applyFrom (number + 1) (hunk.oldStart + hunk.oldCount) (hunk.newStart + made.length) rest left).map
              (after => items.take skipped ++ made ++ after)

def applyHunks [auto eq: DecEq a] (hunks: List (Hunk a)) (items: List a): Result (List a) (Misfit a) :=
  applyFrom 1 1 1 hunks items
