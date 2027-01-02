-- The tool as it is called: texts in, a printed patch, texts out.
namespace Patch.Spec
import Patch (..)
import Std (Bool, byDecision, List, Nat, Text)

-- Hunks of the reversed edits are the reversed hunks.

theorem nearBeforeReverse ∀ (context left: Nat) (edits: List (Edit a)):
    nearBefore context left (reverseEdits edits) = nearBefore context left edits :=
  match edits with
    | [] => byComputing
    | [Keep x, ..more] => rewrite nearBeforeReverse context (left - 1) more
    | [Delete x, ..more] | [Insert x, ..more] => rewrite nearBeforeReverse context context more

theorem gapAfterReverse ∀ (context: Nat) (edits: List (Edit a)):
    gapAfter context (reverseEdits edits) = gapAfter context edits :=
  match edits with
    | [] => byComputing
    | [Keep x, ..more] | [Delete x, ..more] | [Insert x, ..more] => rewrite gapAfterReverse context more

theorem shownReverse ∀ (context: Nat) (edits: List (Edit a)):
    shown context (reverseEdits edits) = shown context edits :=
  rewrite nearBeforeReverse context 0 edits, gapAfterReverse (context + 1) edits

theorem closeReverse ∀ (oldAt newAt: Nat) (joined: List (Edit a)) (hunks: List (Hunk a)):
    closeHunk newAt oldAt (reverseEdits joined) (reverseHunks hunks)
      = reverseHunks (closeHunk oldAt newAt joined hunks) :=
  match joined with | [] | [_, .._] => byComputing

theorem cutReverse ∀ (oldAt newAt: Nat) (edits: List (Edit a)) (marks: List Bool):
    cut newAt oldAt (reverseEdits edits) marks
      = (reverseEdits (cut oldAt newAt edits marks).fst, reverseHunks (cut oldAt newAt edits marks).snd) :=
  match edits, marks with
    | [], _ => byComputing
    | [_, .._], [] => byComputing
    | [Keep x, ..more], [mark, ..marks] =>
      let ih := cutReverse (oldAt + 1) (newAt + 1) more marks
      let closed :=
        closeReverse
          (oldAt + 1)
          (newAt + 1)
          (cut (oldAt + 1) (newAt + 1) more marks).fst
          (cut (oldAt + 1) (newAt + 1) more marks).snd
      (match mark with
        | True => rewrite ih
        | False => rewrite ih, closed)
    | [Delete x, ..more], [mark, ..marks] =>
      let ih := cutReverse (oldAt + 1) newAt more marks
      let closed :=
        closeReverse (oldAt + 1) newAt (cut (oldAt + 1) newAt more marks).fst (cut (oldAt + 1) newAt more marks).snd
      (match mark with
        | True => rewrite ih
        | False => rewrite ih, closed)
    | [Insert x, ..more], [mark, ..marks] =>
      let ih := cutReverse oldAt (newAt + 1) more marks
      let closed :=
        closeReverse oldAt (newAt + 1) (cut oldAt (newAt + 1) more marks).fst (cut oldAt (newAt + 1) more marks).snd
      (match mark with
        | True => rewrite ih
        | False => rewrite ih, closed)

theorem hunksReverse ∀ (context: Nat) (edits: List (Edit a)):
    hunksOf context (reverseEdits edits) = reverseHunks (hunksOf context edits) :=
  rewrite shownReverse context edits, cutReverse 1 1 edits (shown context edits) then closeReverse 1 1 _ _

-- The lines of a patch are lines of the two texts.

theorem itemOnASide ∀ (edits: List (Edit a)) (edit: Edit a)
    (member: edit ∈ edits):
    edit.item ∈ oldSide edits ∨ edit.item ∈ newSide edits :=
  match edits with
    | [first, ..more] =>
      match member with
        | Inl isFirst =>
          rewrite <- isFirst then
            (match first with
              | Keep x | Delete x => Inl (Inl byComputing)
              | Insert x => Inr (Inl byComputing))
        | Inr later =>
          let ih := itemOnASide more edit later
          match first, ih with
            | Keep x, Inl inOld => Inl (Inr inOld)
            | Keep x, Inr inNew => Inr (Inr inNew)
            | Delete x, Inl inOld => Inl (Inr inOld)
            | Delete x, Inr inNew => Inr inNew
            | Insert x, Inl inOld => Inl inOld
            | Insert x, Inr inNew => Inr (Inr inNew)

theorem closeEdits ∀ (oldAt newAt: Nat) (joined edits: List (Edit a)) (hunks: List (Hunk a))
    (inJoined: joined ⊆ edits)
    (inHunks: ∀ (hunk ∈ hunks) => hunk.edits ⊆ edits):
    ∀ (hunk ∈ closeHunk oldAt newAt joined hunks) => hunk.edits ⊆ edits :=
  match joined with
    | [] => inHunks
    | [_, .._] => hunk member =>
      match member with
        | Inl isFirst => rewrite <- isFirst then inJoined
        | Inr later => inHunks hunk later

theorem partsOfStep ∀ (oldAt newAt: Nat) (edit: Edit a) (more: List (Edit a))
    (mark: Bool) (made: (List (Edit a), List (Hunk a)))
    (parts: made.fst ⊆ more ∧ (∀ (hunk ∈ made.snd) => hunk.edits ⊆ more)):
    (if mark then ([edit, ..made.fst], made.snd) else ([], closeHunk oldAt newAt made.fst made.snd)).fst ⊆ [
        edit,
        ..more
      ]
      ∧ (∀ (hunk ∈ (if mark then ([edit, ..made.fst], made.snd)
                    else ([], closeHunk oldAt newAt made.fst made.snd)).snd) => hunk.edits ⊆ [edit, ..more]) :=
  let (inFirst, inHunks) := parts
  match mark with
    | True => (
      _ member =>
        match member with
          | Inl isFirst => Inl isFirst
          | Inr later => Inr (inFirst _ later),
      hunk inMade _ member => Inr (inHunks hunk inMade _ member)
    )
    | False => (
      _ member => member.impossible,
      hunk inMade _ member => Inr (closeEdits oldAt newAt made.fst more made.snd inFirst inHunks hunk inMade _ member)
    )

theorem cutEdits ∀ (oldAt newAt: Nat) (edits: List (Edit a)) (marks: List Bool):
    (cut oldAt newAt edits marks).fst ⊆ edits ∧ (∀ (hunk ∈ (cut oldAt newAt edits marks).snd) => hunk.edits ⊆ edits) :=
  match edits, marks with
    | [], _ => (_ member => member, _ member => member.impossible)
    | [_, .._], [] => (_ member => member.impossible, _ member => member.impossible)
    | [Keep x, ..more], [mark, ..marks] =>
      partsOfStep (oldAt + 1) (newAt + 1) (Keep x) more mark _ (cutEdits (oldAt + 1) (newAt + 1) more marks)
    | [Delete x, ..more], [mark, ..marks] =>
      partsOfStep (oldAt + 1) newAt (Delete x) more mark _ (cutEdits (oldAt + 1) newAt more marks)
    | [Insert x, ..more], [mark, ..marks] =>
      partsOfStep oldAt (newAt + 1) (Insert x) more mark _ (cutEdits oldAt (newAt + 1) more marks)

theorem hunksEdits ∀ (context: Nat) (edits: List (Edit a)): ∀ (hunk ∈ hunksOf context edits) => hunk.edits ⊆ edits :=
  let (inJoined, inHunks) := cutEdits 1 1 edits (shown context edits)
  closeEdits 1 1 _ edits _ inJoined inHunks

theorem editOneLine ∀ (edit: Edit Text) (plain: '\n' ∉ edit.item.toList): '\n' ∉ (printEdit edit).toList :=
  match edit with
    | Keep line => notInJoined [front := [' ']] byDecision plain
    | Delete line => notInJoined [front := ['-']] byDecision plain
    | Insert line => notInJoined [front := ['+']] byDecision plain

theorem patchOneLine ∀ (old new: Text): OneLineEach (diffTexts old new) := hunk inHunks edit inHunk =>
  let edits := diff (piecesOf old) (piecesOf new)
  let member: edit ∈ edits := hunksEdits 3 edits hunk inHunks edit inHunk
  editOneLine edit
    (match itemOnASide edits edit member with
      | Inl inOld =>
        Text.splitListAbsent old '\n' _
          (rewrite diffIsPlain (piecesOf old) (piecesOf new), oldSidePlain (piecesOf old) (piecesOf new) at inOld then
            inOld)
      | Inr inNew =>
        Text.splitListAbsent new '\n' _
          (rewrite diffIsPlain (piecesOf old) (piecesOf new), newSidePlain (piecesOf old) (piecesOf new) at inNew then
            inNew))

theorem piecesJoined ∀ (text: Text): textOf (piecesOf text) = text := Text.joinSplit text '\n'
