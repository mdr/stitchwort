--| `Text.split` and `Text.splitOn`, which cut a text at a separator into a `NonEmptyList` of
--| pieces (there is always at least one), and the lemmas that joining the pieces gives the text back
--| and that no piece holds the separator.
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

--| Splitting joined pieces, none with the separator, gives the pieces back:
--| the converse of [`Text.joinSplit`]. For a list, [`Text.splitListJoin`].
theorem Text.splitJoin ∀ (texts: NonEmptyList Text) (separator: Char)
    (absent: ∀ (text ∈ texts.toList) => separator ∉ text.toList):
    Text.split (Text.join texts.toList separator) separator = texts :=
  NonEmptyList.toListInjective _ _
    (Eq.trans
      (Text.splitToList (Text.join texts.toList separator) separator)
      (Text.splitListJoin texts.toList separator texts.toListNotNil absent))

--| No piece of `Text.split` holds the separator: the premise [`Text.splitJoin`] asks for.
theorem Text.splitAbsent ∀ (text: Text) (separator: Char):
    ∀ (piece ∈ (Text.split text separator).toList) => separator ∉ piece.toList :=
  rewrite Text.splitToList text separator then Text.splitListAbsent text separator

--| The loop of `Text.splitOn`, reading the characters. `cur` is the current
--| piece's characters, newest first, `acc` the finished pieces, newest first,
--| and `skip` how many more characters of a separator just found are still to
--| be passed over. `n` is the separator's length less one.
@[tailrec]
def Text.splitOnLoop (sep: List Char) (n: Nat) (cur: List Char) (acc: List Text):
    (chars: List Char) → (skip: Nat) → NonEmptyList Text
  | [], _ => NonEmptyList.reverse { head = MkText (List.reverseOnto cur []), tail = acc }
  | [_, ..chars], Succ skip => Text.splitOnLoop sep n cur acc chars skip
  | [char, ..chars], Zero =>
    let hit := Text.startsWithChars sep [char, ..chars]
    Text.splitOnLoop sep n
      (if hit then [] else [char, ..cur])
      (if hit then [MkText (List.reverseOnto cur []), ..acc] else acc)
      chars
      (if hit then n else Zero)

--| The characters split at each occurrence of the separator, as `Text.splitOn` does it.
def Text.splitOnChars: (sep: List Char) → (chars: List Char) → NonEmptyList Text
  | [], chars => [MkText chars]
  | [first, ..rest], chars => Text.splitOnLoop [first, ..rest] (List.length rest) [] [] chars Zero

--| The pieces between occurrences of the whole separator: `"a--b".splitOn "-"` gives ["a", "", "b"].
--| It scans left to right without overlaps, so
--| `Text.splitOn "aaa" "aa"` gives ["", "a"]. Always at least one piece, and
--| `Text.splitOn text s` of a text without `s` is `[text]`. An empty separator
--| doesn't split: the result is `[text]`, as in Lean's `String.splitOn`.
def Text.splitOn (text sep: Text): NonEmptyList Text := Text.splitOnChars sep.toList text.toList

--| Each occurrence of `pattern` in the text replaced by `replacement`, scanning left to right without
--| overlaps: `"a-b-c".replace "-" "+"` is `"a+b+c"`, and `"aaa".replace "aa" "b"` is `"ba"`.
--| An empty pattern replaces nothing: the text is returned unchanged.
def Text.replace (text pattern replacement: Text): Text := Text.joinWith (Text.splitOn text pattern).toList replacement

test "replace" :=
  Text.replace "a-b-c" "-" "+" == "a+b+c" ∧ Text.replace "aaa" "aa" "b" == "ba" ∧ Text.replace "abc" "" "x" == "abc"
test "trim ends" := Text.trimStart "  a " == "a " ∧ Text.trimEnd "  a " == "  a"
test "reverse map filter" :=
  Text.reverse "abc" == "cba" ∧ Text.filter "a1b2" Char.isAsciiDigit == "12" ∧ Text.map "ab" (c => 'z') == "zz"

test "split" := Text.split "a,,b" ',' == ["a", "", "b"] ∧ Text.split "" ',' == [""]
test "splitOn" := Text.splitOn "a, b" ", " == ["a", "b"] ∧ Text.splitOn "" "x" == [""]
test "splitOn empty separator" := Text.splitOn "abc" "" == ["abc"]
test "splitOn overlapping" := Text.splitOn "aaa" "aa" == ["", "a"]
test "splitOn at the ends" := Text.splitOn "-a-" "-" == ["", "a", ""]

--| The finished pieces in `acc`, newest first, joined with `sep` and followed
--| by one `sep`, ready for the piece still being read; empty when nothing has
--| finished.
def Text.splitOnFinished (sep: List Char) (acc: List Text): List Char :=
  List.foldRight acc [] (piece folded => List.append folded (List.append (Text.toList piece) sep))

--| A non-empty list of texts joined with `separator` starts with its first
--| text, then the separator, then the rest joined.
theorem Text.joinWithConsNonEmpty ∀ (first: Text) (more: List Text) (sep: Text)
    (nonEmpty: more ≠ []):
    Text.joinWith [first, ..more] sep = Text.append first (Text.append sep (Text.joinWith more sep)) :=
  match more with
    | [] => (nonEmpty byComputing).impossible
    | [next, ..later] => byComputing

--| A single text joined has its own characters.
theorem Text.joinWithSingleToList ∀ (text sep: Text): Text.toList (Text.joinWith [text] sep) = Text.toList text :=
  byComputing

--| A single text joined is itself.
theorem Text.joinWithSingle ∀ (text sep: Text): Text.joinWith [text] sep = text :=
  Text.ext (Text.joinWith [text] sep) text (Text.joinWithSingleToList text sep)

--| Joining finished pieces in `acc` (newest first) and a last `more` list
--| with `sep` is `Text.splitOnFinished` followed by the joined `more` list.
theorem Text.joinWithReverseFinishedMore ∀ (sepChars: List Char) (acc more: List Text)
    (nonEmpty: more ≠ []):
    Text.joinWith (List.append (List.reverse acc) more) (MkText sepChars)
      = MkText (List.append (Text.splitOnFinished sepChars acc) (Text.toList (Text.joinWith more (MkText sepChars)))) :=
  match acc with
    | [] => (Text.fromToList (Text.joinWith more (MkText sepChars))).flipped
    | [piece, ..rest] =>
      let more': List Text := [piece, ..more]
      let moreNonEmpty: more' ≠ [] := List.consNotNil piece more
      calc Text.joinWith (List.append (List.reverse [piece, ..rest]) more) (MkText sepChars)
        _ = Text.joinWith (List.append (List.reverse rest) more') (MkText sepChars) :=
          Eq.cong
            (texts => Text.joinWith texts (MkText sepChars))
            (Eq.trans
              (Eq.cong (xs => List.append xs more) (List.reverseCons piece rest))
              (List.appendAssoc (List.reverse rest) [piece] more))
        _ = MkText
            (List.append (Text.splitOnFinished sepChars rest) (Text.toList (Text.joinWith more' (MkText sepChars)))) :=
          Text.joinWithReverseFinishedMore sepChars rest more' moreNonEmpty
        _ = MkText
            (List.append
              (Text.splitOnFinished sepChars rest)
              (Text.toList
                (Text.append piece (Text.append (MkText sepChars) (Text.joinWith more (MkText sepChars)))))) :=
          Eq.cong MkText
            (Eq.cong
              (joined => List.append (Text.splitOnFinished sepChars rest) (Text.toList joined))
              (Text.joinWithConsNonEmpty piece more (MkText sepChars) nonEmpty))
        _ = MkText
            (List.append
              (Text.splitOnFinished sepChars rest)
              (List.append
                (List.append (Text.toList piece) sepChars)
                (Text.toList (Text.joinWith more (MkText sepChars))))) :=
          Eq.cong MkText
            (Eq.cong
              (tails => List.append (Text.splitOnFinished sepChars rest) tails)
              (List.appendAssoc
                (Text.toList piece)
                sepChars
                (Text.toList (Text.joinWith more (MkText sepChars)))).flipped)
        _ = MkText
            (List.append
              (List.append (Text.splitOnFinished sepChars rest) (List.append (Text.toList piece) sepChars))
              (Text.toList (Text.joinWith more (MkText sepChars)))) :=
          Eq.cong MkText
            (List.appendAssoc
              (Text.splitOnFinished sepChars rest)
              (List.append (Text.toList piece) sepChars)
              (Text.toList (Text.joinWith more (MkText sepChars)))).flipped

--| Joining the reversed accumulator of finished pieces and the current piece
--| is `Text.splitOnFinished` followed by the current piece's characters.
theorem Text.joinWithFinished ∀ (sepChars: List Char) (acc: List Text) (cur: List Char):
    Text.joinWith
      (NonEmptyList.reverse { head = MkText (List.reverseOnto cur []), tail = acc }).toList
      (MkText sepChars)
      = MkText (List.append (Text.splitOnFinished sepChars acc) (List.reverseOnto cur [])) :=
  let head := MkText (List.reverseOnto cur [])
  rewrite NonEmptyList.reverseToList { head = head, tail = acc },
      List.reverseCons head acc,
      Text.joinWithReverseFinishedMore sepChars acc [head] (List.consNotNil head []),
      Text.joinWithSingleToList head (MkText sepChars)

--| The pieces `Text.splitOnLoop` returns, joined with the separator, are the
--| finished pieces in `acc`, the current piece `cur`, the remaining `chars`,
--| and the characters skipped in a separator: `Text.splitOnFinished sep acc
--| ++ reverseOnto cur [] ++ drop chars skip`.
theorem Text.splitOnLoopJoin ∀ (first: Char) (rest: List Char) (acc: List Text) (cur chars: List Char) (skip: Nat):
    Text.joinWith
      (Text.splitOnLoop [first, ..rest] (List.length rest) cur acc chars skip).toList
      (MkText [first, ..rest])
      = MkText
        (List.append
          (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur []))
          (List.drop chars skip)) :=
  match chars with
    | [] =>
      rewrite List.dropNil skip,
          List.appendNil (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur [])) then
        Text.joinWithFinished [first, ..rest] acc cur
    | [char, ..chars] =>
      match skip with
        | Succ skip => Text.splitOnLoopJoin first rest acc cur chars skip
        | Zero =>
          match hit: Text.startsWithChars [first, ..rest] [char, ..chars] with
            | False =>
              let pSame: List.reverseOnto [char, ..cur] [] = List.append (List.reverseOnto cur []) [char] :=
                List.reverseOntoAppend cur [char]
              let listSame: List.append
                (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto [char, ..cur] []))
                chars
                = List.append (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur [])) [
                  char,
                  ..chars
                ] :=
                calc List.append
                  (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto [char, ..cur] []))
                  chars
                  _ = List.append
                      (List.append
                        (Text.splitOnFinished [first, ..rest] acc)
                        (List.append (List.reverseOnto cur []) [char]))
                      chars :=
                    Eq.cong
                      (front => List.append front chars)
                      (Eq.cong (piece => List.append (Text.splitOnFinished [first, ..rest] acc) piece) pSame)
                  _ = List.append
                      (Text.splitOnFinished [first, ..rest] acc)
                      (List.append (List.append (List.reverseOnto cur []) [char]) chars) :=
                    List.appendAssoc
                      (Text.splitOnFinished [first, ..rest] acc)
                      (List.append (List.reverseOnto cur []) [char])
                      chars
                  _ = List.append
                      (Text.splitOnFinished [first, ..rest] acc)
                      (List.append (List.reverseOnto cur []) [char, ..chars]) :=
                    Eq.cong
                      (tail => List.append (Text.splitOnFinished [first, ..rest] acc) tail)
                      (List.appendAssoc (List.reverseOnto cur []) [char] chars)
                  _ = List.append (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur [])) [
                      char,
                      ..chars
                    ] :=
                    (List.appendAssoc (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur []) [
                      char,
                      ..chars
                    ]).flipped
              Eq.trans (Text.splitOnLoopJoin first rest acc [char, ..cur] chars Zero) (Eq.cong MkText listSame)
            | True =>
              match Text.startsWithCharsRest [first, ..rest] [char, ..chars] hit with
                | Witness rem same =>
                  let charSame: char = first := List.consInjectiveHead same
                  let tailSame: chars = List.append rest rem :=
                    List.consInjective first chars (List.append rest rem) (rewrite charSame at same then same)
                  let dropSame: List.drop chars (List.length rest) = rem :=
                    Eq.trans (Eq.cong (l => List.drop l (List.length rest)) tailSame) (List.dropAppend rest rem)
                  let acc': List Text := [MkText (List.reverseOnto cur []), ..acc]
                  let listSame: List.append
                    (List.append (Text.splitOnFinished [first, ..rest] acc') (List.reverseOnto [] []))
                    (List.drop chars (List.length rest))
                    = List.append (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur [])) [
                      char,
                      ..chars
                    ] :=
                    calc List.append
                      (List.append (Text.splitOnFinished [first, ..rest] acc') (List.reverseOnto [] []))
                      (List.drop chars (List.length rest))
                      _ = List.append
                          (Text.splitOnFinished [first, ..rest] acc')
                          (List.drop chars (List.length rest)) :=
                        Eq.cong
                          (front => List.append front (List.drop chars (List.length rest)))
                          (List.appendNil (Text.splitOnFinished [first, ..rest] acc'))
                      _ = List.append (Text.splitOnFinished [first, ..rest] acc') rem :=
                        Eq.cong (front => List.append (Text.splitOnFinished [first, ..rest] acc') front) dropSame
                      _ = List.append
                          (List.append
                            (Text.splitOnFinished [first, ..rest] acc)
                            (List.append (List.reverseOnto cur []) [first, ..rest]))
                          rem := byComputing
                      _ = List.append
                          (Text.splitOnFinished [first, ..rest] acc)
                          (List.append (List.append (List.reverseOnto cur []) [first, ..rest]) rem) :=
                        List.appendAssoc
                          (Text.splitOnFinished [first, ..rest] acc)
                          (List.append (List.reverseOnto cur []) [first, ..rest])
                          rem
                      _ = List.append
                          (Text.splitOnFinished [first, ..rest] acc)
                          (List.append (List.reverseOnto cur []) (List.append [first, ..rest] rem)) :=
                        Eq.cong
                          (tail => List.append (Text.splitOnFinished [first, ..rest] acc) tail)
                          (List.appendAssoc (List.reverseOnto cur []) [first, ..rest] rem)
                      _ = List.append
                          (Text.splitOnFinished [first, ..rest] acc)
                          (List.append (List.reverseOnto cur []) [char, ..chars]) :=
                        Eq.cong
                          (tail =>
                            List.append
                              (Text.splitOnFinished [first, ..rest] acc)
                              (List.append (List.reverseOnto cur []) tail))
                          same.flipped
                      _ = List.append
                          (List.append (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur []))
                          [char, ..chars] :=
                        (List.appendAssoc (Text.splitOnFinished [first, ..rest] acc) (List.reverseOnto cur []) [
                          char,
                          ..chars
                        ]).flipped
                  Eq.trans (Text.splitOnLoopJoin first rest acc' [] chars (List.length rest)) (Eq.cong MkText listSame)

--| Joining the pieces of `Text.splitOn` with the separator gives the text
--| back, including an empty separator (which leaves `[text]`).
theorem Text.joinWithSplitOn ∀ (text sep: Text): Text.joinWith (Text.splitOn text sep).toList sep = text :=
  match sep with
    | MkText [] => rewrite Text.joinWithSingle (MkText (Text.toList text)) (MkText []) then Text.fromToList text
    | MkText [first, ..rest] =>
      rewrite Text.splitOnLoopJoin first rest [] [] (Text.toList text) Zero then Text.fromToList text

--| No piece `Text.splitOnLoop` returns holds `sep`, when no finished piece in `acc` does and the
--| current piece takes in no occurrence: whatever of the input still to be read (`seen`, its start)
--| holds no `sep`, the current piece followed by it holds none either. The proof follows the loop: a
--| character goes onto the current piece only where `sep` doesn't start, so it goes onto `seen` too.
theorem Text.splitOnLoopAbsent ∀ (sep: List Char)
    (some: sep ≠ [])
    (n: Nat) (cur: List Char) (acc: List Text) (chars: List Char) (skip: Nat)
    (done: ∀ (piece ∈ acc) => Text.containsChars sep piece.toList = False)
    (current: ∀ (seen after: List Char) (parts: List.drop chars skip = seen ++ after) (without: Text.containsChars sep
        seen
      = False) => Text.containsChars sep (cur.reverseOnto seen) = False):
    ∀ (piece ∈ (Text.splitOnLoop sep n cur acc chars skip).toList) => Text.containsChars sep piece.toList = False :=
  let nothing: Text.containsChars sep [] = False := match sep with
    | [] => (some byComputing).impossible
    | [_, .._] => byComputing
  match chars, skip with
    | [], _ =>
      let last: Text.containsChars sep (cur.reverseOnto []) = False := current [] [] (List.dropNil skip) nothing
      piece member =>
        let listed: piece ∈ [MkText (cur.reverseOnto []), ..acc] :=
          (List.memReverse piece [MkText (cur.reverseOnto []), ..acc]).forward
            (rewrite NonEmptyList.reverseToList { head = MkText (cur.reverseOnto []), tail = acc } at member then
              member)
        match listed with
          | Inl same => rewrite <- same then last
          | Inr earlier => done piece earlier
    | [_, ..rest], Succ more => Text.splitOnLoopAbsent sep some n cur acc rest more done current
    | [char, ..rest], Zero =>
      match hit: Text.startsWithChars sep [char, ..rest] with
        | True =>
          let finished: Text.containsChars sep (cur.reverseOnto []) = False :=
            current [] [char, ..rest] byComputing nothing
          Text.splitOnLoopAbsent sep some n []
            [MkText (cur.reverseOnto []), ..acc]
            rest
            n
            (piece member =>
              match member with
                | Inl same => rewrite <- same then finished
                | Inr earlier => done piece earlier)
            (seen after parts without => without)
        | False => Text.splitOnLoopAbsent sep some n [char, ..cur] acc rest Zero done (seen after parts without =>
          let whole: [char, ..rest] = [char, ..seen] ++ after := Eq.cong (Cons char) parts
          let apart: Text.startsWithChars sep [char, ..seen] = False :=
            match short: Text.startsWithChars sep [char, ..seen] with
              | False => byComputing
              | True =>
                let longer := Text.startsWithCharsAppendRight sep [char, ..seen] after short
                rewrite <- whole, hit at longer then cases
          current [char, ..seen] after whole (rewrite apart then without))

--| No piece of `Text.splitOn` holds the separator, whatever its length: occurrences that overlap are
--| taken left to right, so `"aaa".splitOn "aa"` is `["", "a"]`. Only an empty separator, which
--| splits nothing, is held by the one piece. For a separator of one character,
--| [`Text.containsCharsSingle`] says this as `∉`.
theorem Text.splitOnAbsent ∀ (text sep: Text)
    (some: sep ≠ ""):
    ∀ (piece ∈ (text.splitOn sep).toList) => ¬(piece.contains sep) :=
  match sep with
    | MkText [] => (some byComputing).impossible
    | MkText [first, ..rest] =>
      let absent :=
        Text.splitOnLoopAbsent
          [first, ..rest]
          (List.consNotNil first rest)
          (List.length rest)
          []
          []
          text.toList
          Zero
          (piece member => member.impossible)
          (seen after parts without => without)
      piece member held => Bool.trueNotFalse (held.flipped.trans (absent piece member))

test "splitOn joins back" :=
  Text.joinWith (Text.splitOn "a, b" ", ").toList ", " == "a, b"
    ∧ Text.joinWith (Text.splitOn "aaa" "aa").toList "aa" == "aaa"
    ∧ Text.joinWith (Text.splitOn "abc" "").toList "" == "abc"
