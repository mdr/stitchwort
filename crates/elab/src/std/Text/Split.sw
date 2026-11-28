--| `Text.split` and `Text.splitOn`, which cut a text at a separator into a `NonEmptyList` of
--| pieces (there is always at least one), and the lemma that joining the pieces gives the text back.
-- Its own file, not part of Text/Text.sw, because the pieces are a `NonEmptyList` and
-- NonEmptyList/NonEmptyList.sw needs the sorting lemmas, which need the toolkit.

--| The fields `Text.splitTexts` gives are never none.
theorem Text.splitTextsNotNil ∀ (state: Pair (List Char) (List (List Char))): Text.splitTexts state ≠ [] :=
  match state with | MkPair field fields => List.consNotNil (MkText field) (Text.textsOf fields)

--| `Text.splitList` is never empty.
theorem Text.splitListNotNil ∀ (text: Text) (separator: Char): Text.splitList text separator ≠ [] :=
  Text.splitTextsNotNil (Text.splitChars separator text.toList)

--| The pieces between separators, keeping empty ones: splitting "a,,b" on ',' gives
--| `["a", "", "b"]`, and splitting "" gives `[""]`. Always at least one piece, so `.head` and
--| `.last` are values. [`Text.splitToList`] says it is [`Text.splitList`] as a `NonEmptyList`.
def Text.split (text: Text) (separator: Char): NonEmptyList Text :=
  List.toNonEmpty (Text.splitList text separator) [nonEmpty := Text.splitListNotNil text separator]

--| The pieces of `Text.split`, as a plain list, are `Text.splitList`'s.
theorem Text.splitToList ∀ (text: Text) (separator: Char):
    (Text.split text separator).toList = Text.splitList text separator :=
  List.toNonEmptyToList (Text.splitList text separator) [nonEmpty := Text.splitListNotNil text separator]

--| The pieces joined with the separator between them are the text.
theorem Text.joinSplit ∀ (t: Text) (s: Char): Text.join (Text.split t s).toList s = t := match t with
  | MkText cs =>
    calc Text.join (Text.split (MkText cs) s).toList s
      _ = Text.join (Text.splitTexts (Text.splitChars s cs)) s :=
        Eq.cong (pieces => Text.join pieces s) (Text.splitToList (MkText cs) s)
      _ = MkText (Text.joinPair s (Text.splitChars s cs)) := Text.joinSplitTexts s (Text.splitChars s cs)
      _ = MkText cs := Eq.cong MkText (Text.joinSplitChars s cs)

--| The loop of `Text.splitOn`, reading the characters. `cur` is the current
--| piece's characters, newest first, `acc` the finished pieces, newest first,
--| and `skip` how many more characters of a separator just found are still to
--| be passed over. `n` is the separator's length less one.
@[tailrec]
def Text.splitOnLoop (sep: List Char) (n: Nat) (cur: List Char) (acc: List Text):
    (chars: List Char) → (skip: Nat) → NonEmptyList Text
  | [], skip => NonEmptyList.reverse { head = MkText (List.reverseOnto cur []), tail = acc }
  | [char, ..chars], Succ skip => Text.splitOnLoop sep n cur acc chars skip
  | [char, ..chars], Zero =>
    let hit := Text.startsWithChars sep [char, ..chars]
    Text.splitOnLoop sep n
      (if hit then [] else [char, ..cur])
      (if hit then [MkText (List.reverseOnto cur []), ..acc] else acc)
      chars
      (if hit then n else Zero)

--| The characters split at each occurrence of the separator, as `Text.splitOn` does it.
def Text.splitOnChars: (sep: List Char) → (chars: List Char) → NonEmptyList Text
  | [], chars => { head = MkText chars, tail = [] }
  | [first, ..rest], chars => Text.splitOnLoop [first, ..rest] (List.length rest) [] [] chars Zero

--| The pieces between occurrences of the whole separator: `"a--b".splitOn "-"` gives ["a", "", "b"].
--| It scans left to right without overlaps, so
--| `Text.splitOn "aaa" "aa"` gives ["", "a"]. Always at least one piece, and
--| `Text.splitOn text s` of a text without `s` is `[text]`. An empty separator
--| doesn't split: the result is `[text]`, as in Lean's `String.splitOn`.
def Text.splitOn (text sep: Text): NonEmptyList Text := Text.splitOnChars sep.toList text.toList

test "split" := Text.split "a,,b" ',' == ["a", "", "b"] ∧ Text.split "" ',' == [""]
test "splitOn" := Text.splitOn "a, b" ", " == ["a", "b"] ∧ Text.splitOn "" "x" == [""]
test "splitOn empty separator" := Text.splitOn "abc" "" == ["abc"]
test "splitOn overlapping" := Text.splitOn "aaa" "aa" == ["", "a"]
test "splitOn at the ends" := Text.splitOn "-a-" "-" == ["", "a", ""]
