-- What is proved about `patch`. The lemmas behind each statement are in
-- Lemmas.sw, in the same namespace.
namespace Patch.Spec
import Patch (..)
import Std (DecEq, List, Nat, Option, Result, Text)

--| `small` can be made from `large` by leaving items out.
type Subsequence (a: Type): (small large: List a) → Prop =
  | Nothing: Subsequence a [] []
  | Skip (x: a) (small large: List a) (rest: Subsequence a small large): Subsequence a small [x, ..large]
  | Take (x: a) (small large: List a) (rest: Subsequence a small large): Subsequence a [x, ..small] [x, ..large]

--| (a) Applying the edits between `old` and `new` to `old` gives `new`.
theorem diffApplies ∀ [auto eq: DecEq a] (old new: List a): applyEdits (diff old new) old = Some new :=
  rewrite diffIsPlain old new then
    let whole := applyOwnSide (plainDiff old new)
    rewrite oldSidePlain old new, newSidePlain old new at whole then whole

--| (b) The same edits reversed, applied to `new`, give `old`.
theorem reverseApplies ∀ [auto eq: DecEq a] (old new: List a):
    applyEdits (reverseEdits (diff old new)) new = Some old :=
  rewrite diffIsPlain old new then
    let whole := applyOwnSide (reverseEdits (plainDiff old new))
    rewrite oldSideReverse, newSideReverse, oldSidePlain old new, newSidePlain old new at whole then whole

--| (c) The kept items are a common subsequence of both lists.
theorem keptIsCommon ∀ [auto eq: DecEq a] (old new: List a):
    Subsequence a (keptItems (diff old new)) old ∧ Subsequence a (keptItems (diff old new)) new :=
  rewrite diffIsPlain old new then
    let inOld := keptInOld (plainDiff old new)
    let inNew := keptInNew (plainDiff old new)
    rewrite oldSidePlain old new at inOld then rewrite newSidePlain old new at inNew then (inOld, inNew)

--| (d) The table gives the very script of the plain recursion.
theorem diffIsPlain ∀ [auto eq: DecEq a] (old new: List a): diff old new = plainDiff old new :=
  rewrite tableIsPlain old new, plainRowFirst old new

--| (e) No common subsequence is longer than what the edits keep.
theorem keepsTheMost ∀ [auto eq: DecEq a] (old new common: List a)
    (inOld: Subsequence a common old)
    (inNew: Subsequence a common new):
    common.length ≤ (keptItems (diff old new)).length :=
  rewrite diffIsPlain old new, <- keptCounted old new then plainKeepsTheMost old new common inOld inNew

--| No line of the hunks holds a newline.
def OneLineEach (hunks: List (Hunk Text)): Prop :=
  ∀ (hunk ∈ hunks) (edit ∈ hunk.edits) => '\n' ∉ (printEdit edit).toList

--| (f) A patch whose lines hold no newline is read back as it was. The lines
--| of a patch made by `diffTexts` never do: they are pieces between newlines.
theorem printedPatchReadsBack ∀ (hunks: List (Hunk Text))
    (plain: OneLineEach hunks):
    readPatch (printPatch hunks) = Ok hunks :=
  rewrite Text.splitListJoin (printRows hunks ++ [""]) '\n' (rowsNotNone hunks) (rowsOneLine hunks plain),
      readPrinted hunks 1

--| (g) If one side changed nothing, the merge is the other side.
theorem mergeMineUnchanged ∀ [auto eq: DecEq a] (base theirs: List a): settled (merge base base theirs) = Some theirs :=
  rewrite diffIsPlain base base, plainSame base, diffIsPlain base theirs then
    let walked := walkMineKept (plainDiff base theirs)
    rewrite oldSidePlain base theirs, newSidePlain base theirs at walked then mineClosed _ _ walked

theorem mergeTheirsUnchanged ∀ [auto eq: DecEq a] (base mine: List a): settled (merge base mine base) = Some mine :=
  rewrite diffIsPlain base base, plainSame base, diffIsPlain base mine then
    let walked := walkTheirsKept (plainDiff base mine)
    rewrite oldSidePlain base mine, newSidePlain base mine at walked then theirsClosed _ _ walked

--| Beyond the list: the hunks, which leave most kept items out, still turn
--| `old` into `new`, whatever the number of items kept around a change.
theorem hunksApply ∀ [auto eq: DecEq a] (context: Nat) (old new: List a):
    applyHunks (hunksOf context (diff old new)) old = Ok new :=
  rewrite diffIsPlain old new then
    let whole := hunksTurn context (plainDiff old new)
    rewrite oldSidePlain old new, newSidePlain old new at whole then whole

theorem hunksUnapply ∀ [auto eq: DecEq a] (context: Nat) (old new: List a):
    applyHunks (reverseHunks (hunksOf context (diff old new))) new = Ok old :=
  rewrite <- hunksReverse context (diff old new), diffIsPlain old new then
    let whole := hunksTurn context (reverseEdits (plainDiff old new))
    rewrite oldSideReverse, newSideReverse, oldSidePlain old new, newSidePlain old new at whole then whole

--| The tool itself: the text that `patch diff` prints, applied to `old`, gives
--| `new`, and applied in reverse to `new` gives `old`. For any two texts.
theorem diffThenApply ∀ (old new: Text): applyText (printPatch (diffTexts old new)) old = Ok new :=
  rewrite printedPatchReadsBack (diffTexts old new) (patchOneLine old new),
      hunksApply 3 (piecesOf old) (piecesOf new),
      piecesJoined new

theorem diffThenUnapply ∀ (old new: Text): unapplyText (printPatch (diffTexts old new)) new = Ok old :=
  rewrite printedPatchReadsBack (diffTexts old new) (patchOneLine old new),
      hunksUnapply 3 (piecesOf old) (piecesOf new),
      piecesJoined old

--| The addition: the patch that `diff --ignore-blanks` prints applies to `old`,
--| and what it makes differs from `new` only in blanks at line ends.
theorem looseDiffThenApply ∀ (old new: Text):
    ∃ (made: Text) => applyText (printPatch (looseDiffTexts old new)) old = Ok made
      ∧ (piecesOf made).map .trimEnd = (piecesOf new).map .trimEnd :=
  let edits := diffBy .trimEnd (piecesOf old) (piecesOf new)
  let (fromOld, toNew) := diffBySides .trimEnd (piecesOf old) (piecesOf new)
  let applied := hunksTurn 3 edits
  let (notEmpty, plain) := looseLines old new
  rewrite fromOld at applied then
    (
      textOf (newSide edits),
      (rewrite printedPatchReadsBack (looseDiffTexts old new) (looseOneLine old new), applied),
      (rewrite joinedPieces (newSide edits) notEmpty plain, toNew)
    )
