-- Hunks applied to the old list give the new one.
namespace Patch.Spec
import Patch (..)
import Std (Bool, DecEq, List, Nat, Result)

--| Marks that leave only kept items out.
def Covers: List (Edit a) → List Bool → Prop
  | [], _ => Unit
  | [_, .._], [] => Void
  | [edit, ..edits], [mark, ..marks] => (mark = True ∨ edit.isKeep) ∧ Covers edits marks

theorem marksCover ∀ (context gaps left: Nat) (edits: List (Edit a)):
    Covers edits
      (List.zipWith (nearBefore context left edits) (gapAfter gaps edits) (before gap => before || gap <= context)) :=
  match edits with
    | [] => ()
    | [Keep x, ..more] => (Inr byComputing, marksCover context gaps (left - 1) more)
    | [Delete x, ..more] => (Inl byComputing, marksCover context gaps context more)
    | [Insert x, ..more] => (Inl byComputing, marksCover context gaps context more)

--| `hunks` turn `old` into `new` when `skipped` comes before both and the
--| first of `old` is at `oldAt`, the first of `new` at `newAt`.
def Turns [auto eq: DecEq a] (oldAt newAt: Nat) (hunks: List (Hunk a)) (old new: List a): Prop :=
  ∀ (number oldFrom newFrom: Nat) (skipped: List a) => oldFrom + skipped.length = oldAt
    → newFrom + skipped.length = newAt
    → applyFrom number oldFrom newFrom hunks (skipped ++ old) = Ok (skipped ++ new)

--| One hunk, where the next item is `skipped.length` before its start.
theorem hunkTurns ∀ [auto eq: DecEq a] (oldAt newAt: Nat) (joined: List (Edit a))
    (hunks: List (Hunk a)) (old new: List a)
    (rest: Turns (oldAt + (oldSide joined).length) (newAt + (newSide joined).length) hunks old new):
    Turns oldAt newAt
      [{ oldStart = oldAt, newStart = newAt, edits = joined }, ..hunks]
      (oldSide joined ++ old)
      (newSide joined ++ new) :=
  number oldFrom newFrom skipped oldHere newHere =>
    let hunk: Hunk a := { oldStart = oldAt, newStart = newAt, edits = joined }
    let items := skipped ++ (oldSide joined ++ old)
    let skips: skipped.length = oldAt - oldFrom := arithmetic
    let long: items.length = skipped.length + (oldSide joined ++ old).length := List.lengthAppend _ _
    let ran: runEdits oldAt joined (items.drop (oldAt - oldFrom)) = Ok (newSide joined, old) :=
      rewrite List.dropAppendLength skipped (oldSide joined ++ old) _ skips then runOwnSide oldAt joined old
    let after :=
      rest (number + 1) (oldAt + (oldSide joined).length) (newAt + (newSide joined).length) [] arithmetic arithmetic
    calc applyFrom number oldFrom newFrom [hunk, ..hunks] items
      _ = (applyFrom
          (number + 1)
          (hunk.oldStart + hunk.oldCount)
          (hunk.newStart + (newSide joined).length)
          hunks
          old).map
          (after => items.take (oldAt - oldFrom) ++ newSide joined ++ after) :=
        applyFrom.eq2.ifFalse.ifFalse.ifFalse.alt2 number oldFrom newFrom items hunk hunks arithmetic arithmetic
            arithmetic _ _ ran
      _ = Ok (items.take (oldAt - oldFrom) ++ newSide joined ++ new) := rewrite after
      _ = Ok (skipped ++ (newSide joined ++ new)) :=
        rewrite List.takeAppendLength skipped (oldSide joined ++ old) _ skips

theorem closedTurns ∀ [auto eq: DecEq a] (oldAt newAt: Nat) (joined: List (Edit a))
    (hunks: List (Hunk a)) (old new: List a)
    (rest: Turns (oldAt + (oldSide joined).length) (newAt + (newSide joined).length) hunks old new):
    Turns oldAt newAt (closeHunk oldAt newAt joined hunks) (oldSide joined ++ old) (newSide joined ++ new) :=
  match joined with
    | [] => rest
    | [edit, ..more] => hunkTurns oldAt newAt [edit, ..more] hunks old new rest

--| What `cut` gives: the edits of the open hunk, then hunks for what is left.
type CutOf (a: Type) [auto eq: DecEq a] (oldAt newAt: Nat) (edits: List (Edit a))
    (made: (List (Edit a), List (Hunk a))) (old new: List a): Prop = {
  oldParts: oldSide edits = oldSide made.fst ++ old,
  newParts: newSide edits = newSide made.fst ++ new,
  turns: Turns (oldAt + (oldSide made.fst).length) (newAt + (newSide made.fst).length) made.snd old new
}

theorem cutTurns ∀ [auto eq: DecEq a] (oldAt newAt: Nat) (edits: List (Edit a)) (marks: List Bool)
    (covers: Covers edits marks):
    ∃ (old new: List a) => CutOf a oldAt newAt edits (cut oldAt newAt edits marks) old new :=
  match edits, marks with
    | [], _ => (
      [],
      [],
      { oldParts = byComputing, newParts = byComputing, turns = number oldFrom newFrom skipped _ _ => byComputing }
    )
    | [Keep x, ..more], [True, ..marks] =>
      let (old, new, ih) := cutTurns (oldAt + 1) (newAt + 1) more marks covers.right
      (
        old,
        new,
        {
          oldParts = (rewrite ih.oldParts),
          newParts = (rewrite ih.newParts),
          turns = number oldFrom newFrom skipped oldHere newHere =>
            ih.turns number oldFrom newFrom skipped arithmetic arithmetic
        }
      )
    | [Insert x, ..more], [True, ..marks] =>
      let (old, new, ih) := cutTurns oldAt (newAt + 1) more marks covers.right
      (
        old,
        new,
        {
          oldParts = ih.oldParts,
          newParts = (rewrite ih.newParts),
          turns = number oldFrom newFrom skipped oldHere newHere =>
            ih.turns number oldFrom newFrom skipped arithmetic arithmetic
        }
      )
    | [Delete x, ..more], [True, ..marks] =>
      let (old, new, ih) := cutTurns (oldAt + 1) newAt more marks covers.right
      (
        old,
        new,
        {
          oldParts = (rewrite ih.oldParts),
          newParts = ih.newParts,
          turns = number oldFrom newFrom skipped oldHere newHere =>
            ih.turns number oldFrom newFrom skipped arithmetic arithmetic
        }
      )
    | [Keep x, ..more], [False, ..marks] =>
      let (old, new, ih) := cutTurns (oldAt + 1) (newAt + 1) more marks covers.right
      let closed := closedTurns (oldAt + 1) (newAt + 1) _ _ old new ih.turns
      (
        [x, ..oldSide more],
        [x, ..newSide more],
        {
          oldParts = byComputing,
          newParts = byComputing,
          turns = number oldFrom newFrom skipped oldHere newHere =>
            let longer: (skipped ++ [x]).length = skipped.length + 1 := List.lengthAppend skipped [x]
            let whole := closed number oldFrom newFrom (skipped ++ [x]) arithmetic arithmetic
            rewrite <- ih.oldParts,
                <- ih.newParts,
                List.appendAssoc skipped [x] (oldSide more),
                List.appendAssoc skipped [x] (newSide more) at whole then
              whole
        }
      )
    | [Insert x, ..more], [False, ..marks] => cases
    | [Delete x, ..more], [False, ..marks] => cases

theorem hunksTurn ∀ [auto eq: DecEq a] (context: Nat) (edits: List (Edit a)):
    applyHunks (hunksOf context edits) (oldSide edits) = Ok (newSide edits) :=
  let marks := shown context edits
  let (old, new, made) := cutTurns 1 1 edits marks (marksCover context (context + 1) 0 edits)
  let whole :=
    closedTurns 1 1
      (cut 1 1 edits marks).fst
      (cut 1 1 edits marks).snd
      old
      new
      made.turns
      1
      1
      1
      []
      byComputing
      byComputing
  rewrite <- made.oldParts, <- made.newParts at whole then whole
