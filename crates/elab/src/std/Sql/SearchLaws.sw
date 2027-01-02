-- The searches that ignore case send few letters to change, not the whole
-- folding table, and decide the same: `translate` changes a character to one of
-- the folded text looked for exactly when folding does. What is taken on trust is
-- that `Sql.Folding.translate`, `Text.contains` and `Text.startsWith` say what the
-- database's `translate`, `strpos` and `starts_with` do.

--| What PostgreSQL's `translate(text, from, to)` gives, for a `from` and a `to`
--| of one length: each character that is in `from` changed to the one at its
--| place in `to`.
-- "Replaces each character in string that matches a character in the from set
-- with the corresponding character in the to set":
-- https://www.postgresql.org/docs/18/functions-string.html. That page doesn't
-- say which counts if a character is in `from` twice. It makes no difference
-- here: `Sql.Folding.letters` pairs a character only with what it folds to.
def Sql.Folding.translate (text from to: Text): Text :=
  let changes := from.toList.zip to.toList
  Text.fromList (text.toList.map (Sql.Folding.changed changes))

--| The character that the first of the changes for it gives, or itself.
def Sql.Folding.changed (changes: List (Char, Char)) (char: Char): Char := match changes.find (.fst == char) with
  | Some (_, to) => to
  | None => char

--| The letters are those that fold to another one, which `folded` has.
theorem Sql.Folding.lettersAre ∀ (folded: Text) (from to: Char):
    (from, to) ∈ Sql.Folding.letters folded ↔ to ∈ folded.toList ∧ from ∈ to.unfoldCase :=
  {
    forward = isIn =>
      let (char, isChar, inOne) := List.memFlatMap.forward isIn
      let (other, isOther, same) := List.memMapElim _ _ _ inOne
      let isTo: char = to := Eq.cong (.snd) same
      let isFrom: other = from := Eq.cong (.fst) same
      rewrite <- isTo, <- isFrom then ((List.memUnique char folded.toList).forward isChar, isOther),
    backward = (isTo, isFrom) =>
      List.memFlatMap.backward (
        to,
        (List.memUnique to folded.toList).backward isTo,
        List.memMapIntro _ from isFrom (other => (other, to))
      )
  }

--| A character is changed to one of a folded text exactly when it folds to it.
--| If it is among the letters, it is changed to what it folds to. If not, it is
--| left, and what it folds to is itself or isn't in the text.
theorem Sql.Folding.changedAlike ∀ (folded: Text) (p char: Char)
    (settled: p.foldCase = p)
    (isIn: p ∈ folded.toList):
    Sql.Folding.changed (Sql.Folding.letters folded) char = p ↔ char.foldCase = p :=
  match found: (Sql.Folding.letters folded).find (.fst == char) with
    | Some (from, to) =>
      let (same, isChange) := List.findSome _ _ _ found
      let isFrom: from = char := Char.ext from char same.read
      let (_, unfolds) := (Sql.Folding.lettersAre folded from to).forward isChange
      let (_, fromFolds) := (Char.unfoldCaseIs to from).forward unfolds
      let folds: char.foldCase = to := Eq.trans (Eq.cong Char.foldCase isFrom).flipped fromFolds
      { forward = same => Eq.trans folds same, backward = same => Eq.trans folds.flipped same }
    | None => {
      forward = same => Eq.trans (Eq.cong Char.foldCase same) settled,
      backward = folds =>
        if same: char = p then same
        else
          let unfolds := (Char.unfoldCaseIs p char).backward (same, folds)
          let isChange := (Sql.Folding.lettersAre folded char p).backward (isIn, unfolds)
          let missed: (char == char) = False := List.findNoneFails _ _ found (char, p) isChange
          Void.impossible (DecEq.soundFalse char char missed byComputing)
    }

--| What [`Sql.foldedFor`]'s SQL gives when its subject is `text`.
def Sql.Folding.value (folded text: Text): Text :=
  let changes := Sql.Folding.letters folded
  if changes.isEmpty then text
  else Sql.Folding.translate text (Text.fromList (changes.map .fst)) (Text.fromList (changes.map .snd))

theorem Sql.Folding.changedNone ∀ (chars: List Char): chars.map (Sql.Folding.changed []) = chars := match chars with
  | [] => byComputing
  | [char, ..rest] => Eq.cong (Cons char) (Sql.Folding.changedNone rest)

theorem Sql.Folding.valueChars ∀ (folded text: Text):
    (Sql.Folding.value folded text).toList = text.toList.map (Sql.Folding.changed (Sql.Folding.letters folded)) :=
  match some: Sql.Folding.letters folded with
    | [] => (Sql.Folding.changedNone text.toList).flipped
    | [change, ..rest] => Eq.cong (text.toList.map ∘ Sql.Folding.changed) (List.zipUnzip [change, ..rest])

theorem Sql.Folding.alike ∀ (part: Text) (p: Char)
    (isIn: p ∈ part.foldCase.toList) (char: Char):
    Sql.Folding.changed (Sql.Folding.letters part.foldCase) char = p ↔ char.foldCase = p :=
  Sql.Folding.changedAlike part.foldCase p char (Text.foldCaseSettled part p isIn) isIn

--| The database finds `part` in a text it has changed with the few letters of
--| [`Sql.foldedFor`] exactly when `part` folded is in the text folded.
theorem Sql.foldedForContains ∀ (part text: Text):
    (Sql.Folding.value part.foldCase text).contains part.foldCase = text.foldCase.contains part.foldCase :=
  Eq.trans
    (Eq.cong (Text.containsChars part.foldCase.toList) (Sql.Folding.valueChars part.foldCase text))
    (Text.containsCharsAlike part.foldCase.toList text.toList _ Char.foldCase (Sql.Folding.alike part))

--| The database finds that a text so changed starts with `part` exactly when the
--| text folded starts with `part` folded.
theorem Sql.foldedForStartsWith ∀ (part text: Text):
    (Sql.Folding.value part.foldCase text).startsWith part.foldCase = text.foldCase.startsWith part.foldCase :=
  Eq.trans
    (Eq.cong (Text.startsWithChars part.foldCase.toList) (Sql.Folding.valueChars part.foldCase text))
    (Text.startsWithCharsAlike part.foldCase.toList text.toList _ Char.foldCase (Sql.Folding.alike part))

--| The database finds a text so changed equal to `part` folded exactly when the
--| two fold to one text.
theorem Sql.foldedForIs ∀ (part text: Text):
    Sql.Folding.value part.foldCase text = part.foldCase ↔ text.foldCase = part.foldCase :=
  let chars := Sql.Folding.valueChars part.foldCase text
  let alike := Sql.Folding.alike part
  {
    forward = same =>
      let sameChars := Eq.trans chars.flipped (Eq.cong Text.toList same)
      Text.toListInjective _ _ (Text.eqCharsAlike _ text.toList _ Char.foldCase alike sameChars),
    backward = same =>
      let sameChars :=
        Text.eqCharsAlike _ text.toList Char.foldCase _
          (p isIn char => Iff.symm (alike p isIn char))
          (Eq.cong Text.toList same)
      Text.toListInjective _ _ (Eq.trans chars sameChars)
  }
