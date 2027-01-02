-- The diff that ignores blanks.
namespace Patch.Spec
import Patch (..)
import Std (DecEq, List, Text)

theorem consParts ∀ [x y: a] [xs ys: List a] (same: [x, ..xs] = [y, ..ys]): x = y ∧ xs = ys := (byFacts, byFacts)

theorem restoreSides ∀ (key: a → k) (edits: List (Edit k)) (old new: List a)
    (fromOld: oldSide edits = old.map key)
    (toNew: newSide edits = new.map key):
    oldSide (restore edits old new) = old ∧ (newSide (restore edits old new)).map key = new.map key :=
  match edits, old, new with
    | [], [], [] => (byComputing, byComputing)
    | [Keep _, ..rest], [x, ..xs], [y, ..ys] =>
      let (inOld, inNew) := restoreSides key rest xs ys (consParts fromOld).right (consParts toNew).right
      let sameKey: key x = key y := rewrite <- (consParts fromOld).left, (consParts toNew).left
      ((rewrite inOld), (rewrite inNew, sameKey))
    | [Delete _, ..rest], [x, ..xs], ys =>
      let (inOld, inNew) := restoreSides key rest xs ys (consParts fromOld).right toNew
      ((rewrite inOld), inNew)
    | [Insert _, ..rest], xs, [y, ..ys] =>
      let (inOld, inNew) := restoreSides key rest xs ys fromOld (consParts toNew).right
      (inOld, rewrite inNew)

theorem restoreItems ∀ (edits: List (Edit k)) (old new: List a):
    ∀ (item ∈ newSide (restore edits old new)) => item ∈ old ∨ item ∈ new :=
  item member =>
    match edits, old, new with
      | [Keep _, ..rest], [x, ..xs], [y, ..ys] =>
        match member with
          | Inl isFirst => Inl (Inl isFirst)
          | Inr later =>
            match restoreItems rest xs ys item later with
              | Inl inOld => Inl (Inr inOld)
              | Inr inNew => Inr (Inr inNew)
      | [Delete _, ..rest], [x, ..xs], ys =>
        match restoreItems rest xs ys item member with
          | Inl inOld => Inl (Inr inOld)
          | Inr inNew => Inr inNew
      | [Insert _, ..rest], xs, [y, ..ys] =>
        match member with
          | Inl isFirst => Inr (Inl isFirst)
          | Inr later =>
            match restoreItems rest xs ys item later with
              | Inl inOld => Inl inOld
              | Inr inNew => Inr (Inr inNew)

--| The script found between keys, over the items themselves.
theorem diffBySides ∀ [auto eq: DecEq k] (key: a → k) (old new: List a):
    oldSide (diffBy key old new) = old ∧ (newSide (diffBy key old new)).map key = new.map key :=
  restoreSides key
    (diff (old.map key) (new.map key))
    old
    new
    (rewrite diffIsPlain (old.map key) (new.map key) then oldSidePlain _ _)
    (rewrite diffIsPlain (old.map key) (new.map key) then newSidePlain _ _)

theorem noneMapped ∀ [key: a → k] (items: List a) (none: [] = items.map key): items = [] := cases

--| Pieces joined and split again.
theorem joinedPieces ∀ (pieces: List Text)
    (notEmpty: pieces ≠ [])
    (plain: ∀ (piece ∈ pieces) => '\n' ∉ piece.toList):
    piecesOf (textOf pieces) = pieces :=
  Text.splitListJoin pieces '\n' notEmpty plain

theorem looseLines ∀ (old new: Text):
    newSide (diffBy .trimEnd (piecesOf old) (piecesOf new)) ≠ []
      ∧ (∀ (line ∈ newSide (diffBy .trimEnd (piecesOf old) (piecesOf new))) => '\n' ∉ line.toList) :=
  let (_, toNew) := diffBySides .trimEnd (piecesOf old) (piecesOf new)
  (
    (empty => rewrite empty at toNew then Text.splitListNotNil new '\n' (noneMapped _ toNew)),
    line member =>
      match restoreItems _ _ _ line member with
        | Inl inOld => Text.splitListAbsent old '\n' line inOld
        | Inr inNew => Text.splitListAbsent new '\n' line inNew
  )

theorem looseOneLine ∀ (old new: Text): OneLineEach (looseDiffTexts old new) := hunk inHunks edit inHunk =>
  let edits := diffBy .trimEnd (piecesOf old) (piecesOf new)
  let (fromOld, _) := diffBySides .trimEnd (piecesOf old) (piecesOf new)
  editOneLine edit
    (match itemOnASide edits edit (hunksEdits 3 edits hunk inHunks edit inHunk) with
      | Inl inOld => Text.splitListAbsent old '\n' _ (rewrite fromOld at inOld then inOld)
      | Inr inNew => (looseLines old new).right _ inNew)
