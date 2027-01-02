--| Text beyond the core: the split/join and length lemmas, and `Text.lines`
--| with `IO.readAllLines`.
-- This file was the prelude's "Lines" section and the few text theorems
-- beside it.

theorem Text.toFromList ∀ (cs: List Char): Text.toList (Text.fromList cs) = cs := byComputing

--| Two texts with the same characters are the same text: [`Text.toList`]
--| loses nothing.
theorem Text.toListInjective ∀ (a b: Text) (same: Text.toList a = Text.toList b): a = b := calc a
  _ = Text.fromList (Text.toList a) := (Text.fromToList a).flipped
  _ = Text.fromList (Text.toList b) := Eq.cong Text.fromList same
  _ = b := Text.fromToList b

--| A text with the empty text after it is the text itself.
theorem Text.appendEmpty ∀ (text: Text): text ++ "" = text := Text.ext _ _ (List.appendNil text.toList)

--| The empty text with a text after it is that text.
theorem Text.emptyAppend ∀ (text: Text): "" ++ text = text := byComputing

--| Appending is associative: `(a ++ b) ++ c = a ++ (b ++ c)`. `++` groups to
--| the right, so this moves the brackets of `(a ++ b) ++ c`, written with them.
theorem Text.appendAssoc ∀ (a b c: Text): (a ++ b) ++ c = a ++ (b ++ c) :=
  Text.ext _ _ (List.appendAssoc a.toList b.toList c.toList)

--| Texts that are equal after the same front are equal:
--| `"id-" ++ a = "id-" ++ b` gives `a = b`.
theorem Text.appendCancelLeft ∀ (front a b: Text) (same: front ++ a = front ++ b): a = b :=
  Text.ext _ _ (List.appendCancelLeft front.toList a.toList b.toList (Eq.cong Text.toList same))

--| Texts that are equal before the same end are equal:
--| `a ++ ".html" = b ++ ".html"` gives `a = b`.
theorem Text.appendCancelRight ∀ (a b end: Text) (same: a ++ end = b ++ end): a = b :=
  Text.ext _ _ (List.appendCancelRight a.toList b.toList end.toList (Eq.cong Text.toList same))

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The character at index `index`, counting from 0, or `None` past the end: as
--| [`List.get`] on [`Text.toList`] ([`Text.getToList`]).
def Text.get (text: Text) (index: Nat): Option Char := text.toList.get index

theorem Text.getToList ∀ (text: Text) (i: Nat): Text.get text i = List.get text.toList i := byComputing

--| How many characters satisfy `p`: as [`List.count`] on [`Text.toList`]
--| ([`Text.countToList`]). `p` may perform abilities, which run in character order.
def Text.count (text: Text) (p: Char → {e} Bool): {e} Nat := text.toList.count p

theorem Text.countToList ∀ (text: Text) (p: Char → Bool): Text.count text p = List.count text.toList p := byComputing

--| Whether some character satisfies `p`: as [`List.any`] on [`Text.toList`]
--| ([`Text.anyToList`]). `p` may perform abilities; it stops being called once a
--| character satisfies it.
def Text.any (text: Text) (p: Char → {e} Bool): {e} Bool := text.toList.any p

theorem Text.anyToList ∀ (text: Text) (p: Char → Bool): Text.any text p = List.any text.toList p := byComputing

--| Whether a character changes the direction text is shown in without
--| being seen itself: the Arabic letter mark U+061C, the left-to-right and
--| right-to-left marks U+200E and U+200F, the embeddings and overrides
--| U+202A to U+202E, and the isolates U+2066 to U+2069. After U+202E a
--| terminal or an editor shows what follows backwards, so text from a
--| stranger that holds one can make a line read as something it isn't.
def Char.changesDirection (char: Char): Bool :=
  let code := char.toNat
  code == 1564 ∨ code == 8206 ∨ code == 8207 ∨ (8234 ≤ code ∧ code ≤ 8238) ∨ (8294 ≤ code ∧ code ≤ 8297)

--| A character as its escape, with four hexadecimal digits: `\u{202e}`.
def Char.escapeOnto (char: Char) (rest: List Char): List Char :=
  let digit := (value: Nat) => ("0123456789abcdef".toList.get (value % 16)).getOrElse '0'
  let code := char.toNat
  ['\\', 'u', '{', digit (code / 4096), digit (code / 256), digit (code / 16), digit code, '}', ..rest]

--| The text with each character that [`Char.changesDirection`] written as
--| its escape, `\u{202e}`, so that what is shown is what is there: for a
--| line a program prints, or a message it sends, that holds text it was
--| given. Other text is unchanged.
def Text.showingDirection (text: Text): Text :=
  if text.any Char.changesDirection then
    Text.fromList
      (text.toList.foldRight [] (char rest => if char.changesDirection then char.escapeOnto rest else [char, ..rest]))
  else text

test "Text.showingDirection: a direction mark is written out, other text is as it was" :=
  "abc\u{202e}dcba \u{2066}x\u{200f}".showingDirection == "abc\\u{202e}dcba \\u{2066}x\\u{200f}"
    ∧ "plain é \u{1F600}".showingDirection == "plain é \u{1F600}"
    ∧ ['\u{61c}', '\u{200e}', '\u{202a}', '\u{2069}', '\u{2029}', '\u{202f}', '\u{2065}', 'a'].map (.changesDirection)
      == [True, True, True, True, False, False, False, False]

--| Whether every character satisfies `p`: as [`List.all`] on [`Text.toList`]
--| ([`Text.allToList`]). `p` may perform abilities; it stops being called once a
--| character fails it.
def Text.all (text: Text) (p: Char → {e} Bool): {e} Bool := text.toList.all p

theorem Text.allToList ∀ (text: Text) (p: Char → Bool): Text.all text p = List.all text.toList p := byComputing

test "Text.get" := Text.get "abc" 0 == Some 'a' ∧ Text.get "abc" 2 == Some 'c' ∧ Text.get "abc" 3 == None

test "Text.count" := Text.count "banana" (== 'a') == 3 ∧ Text.count "abc" (== 'z') == 0 ∧ Text.count "" (== 'a') == 0

--| The character with ASCII letters made upper case: `Char.toAsciiUpper 'a'` is `'A'`,
--| and every other character, accented letters included, is unchanged.
def Char.toAsciiUpper (char: Char): Char :=
  if Char.isAsciiLowercase char then
    (match Char.fromNat (Char.toNat char - 32) with
      | Some upper => upper
      | None => char)
  else char

--| The text with ASCII letters made upper case: `"héllo".toAsciiUpper` is `"HéLLO"`.
--| Only `a` to `z` change, so it is not Unicode case conversion, which the
--| library doesn't have: there is no `toUpper`.
def Text.toAsciiUpper (text: Text): Text := MkText (text.toList.map Char.toAsciiUpper)

test "Text.toAsciiUpper" :=
  Text.toAsciiUpper "héllo, World 9" == "HéLLO, WORLD 9"
    ∧ Text.toAsciiUpper "" == ""
    ∧ Text.toAsciiUpper "ABC" == "ABC"
    ∧ "ab".toAsciiUpper == "AB"

--| The character with ASCII letters made lower case: `Char.toAsciiLower 'A'` is `'a'`,
--| and every other character, accented letters included, is unchanged.
def Char.toAsciiLower (char: Char): Char :=
  if Char.isAsciiUppercase char then
    (match Char.fromNat (Char.toNat char + 32) with
      | Some lower => lower
      | None => char)
  else char

--| The text with ASCII letters made lower case: `"HÉLLO".toAsciiLower` is `"hÉllo"`.
--| Only `A` to `Z` change, so it is not Unicode case conversion, which the
--| library doesn't have: there is no `toLower`. To compare texts ignoring case
--| in any script, [`Text.foldCase`].
def Text.toAsciiLower (text: Text): Text := MkText (text.toList.map Char.toAsciiLower)

test "Text.toAsciiLower" :=
  Text.toAsciiLower "HÉLLO, World 9" == "hÉllo, world 9"
    ∧ Text.toAsciiLower "" == ""
    ∧ Text.toAsciiLower "abc" == "abc"
    ∧ "AB".toAsciiLower == "ab"
    ∧ Char.toAsciiLower 'Z' == 'z'

test "Text.any and Text.all" :=
  Text.any "abc" (== 'b') ∧ ¬(Text.any "abc" (== 'z')) ∧ Text.all "aaa" (== 'a') ∧ ¬(Text.all "aba" (== 'a'))

theorem Text.lengthAppend ∀ (a b: Text): Text.length (Text.append a b) = Text.length a + Text.length b :=
  List.lengthAppend (Text.toList a) (Text.toList b)

--| The text made `width` characters long with copies of `char` after it: `Text.padRight "ab" 5 '.'` is `"ab..."`.
--| It is `text` itself when that is already `width` long or longer.
def Text.padRight (text: Text) (width: Nat) (char: Char): Text := text.toList.padRight width char |> Text.fromList

theorem Text.padRightExample: Text.padRight "ab" 5 '.' = "ab..." := byComputing

theorem Text.padRightLongEnough: Text.padRight "ab" 1 '.' = "ab" := byComputing

--| Whether `a` comes before `b`, lexicographically by scalar value.
def Text.less (a b: Text): Bool := Ordering.isLess (Text.compare a b)

--| A first field and the fields after it, joined with `separator` between each two.
def Text.joinPair (separator: Char): (state: Pair (List Char) (List (List Char))) → List Char
  | MkPair field fields => Text.joinChars separator field fields

theorem Text.joinCons ∀ (s c: Char) (f: List Char) (fs: List (List Char)):
    Text.joinChars s [c, ..f] fs = [c, ..Text.joinChars s f fs] :=
  match fs with | [] | [_, .._] => byComputing

theorem Text.joinSplitCons ∀ (s c: Char) (cs: List Char):
    ∀ (p: Pair (List Char) (List (List Char))) => Text.joinPair s p = cs
      → ∀ (d: Decidable (c = s)) => Text.joinPair s (Text.splitCons s c (Decidable.holds d) p) = [c, ..cs]
  | MkPair f fs, h, { holds = True, sound = e, complete = _ } =>
    Eq.trans (Eq.cong (Cons s) h) (Eq.cong (x => [x, ..cs]) (e byComputing).flipped)
  | MkPair f fs, h, { holds = False, sound = _, complete = _ } => Eq.trans (Text.joinCons s c f fs) (Eq.cong (Cons c) h)

theorem Text.joinSplitChars ∀ (s: Char) (cs: List Char): Text.joinPair s (Text.splitChars s cs) = cs := match cs with
  | [] => byComputing
  | [c, ..cs] => Text.joinSplitCons s c cs (Text.splitChars s cs) (Text.joinSplitChars s cs) (Char.decEq c s)

theorem Text.charListsOfTexts ∀ (fs: List (List Char)): Text.charListsOf (Text.textsOf fs) = fs := match fs with
  | [] => byComputing
  | [f, ..fs] => Eq.cong (Cons f) (Text.charListsOfTexts fs)

theorem Text.joinSplitTexts ∀ (s: Char) (p: Pair (List Char) (List (List Char))):
    Text.join (Text.splitTexts p) s = MkText (Text.joinPair s p) :=
  match p with | MkPair f fs => Eq.cong (l => MkText (Text.joinChars s f l)) (Text.charListsOfTexts fs)

-- Splitting what was joined.

--| Characters without the separator are one field.
theorem Text.splitCharsNone ∀ (separator: Char) (chars: List Char)
    (absent: separator ∉ chars):
    Text.splitChars separator chars = MkPair chars [] :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let ih := Text.splitCharsNone separator rest (among => absent (Inr among))
      match same: Char.decEq char separator with
        | { holds = True, sound, complete = _ } => (absent (Inl (sound byComputing))).impossible
        | { holds = False, sound = _, complete = _ } => rewrite Text.splitChars.eq2, same, ih

--| Characters up to the first separator are the first field, and what
--| follows it is split on its own.
theorem Text.splitCharsAt ∀ (separator: Char) (front more: List Char)
    (absent: separator ∉ front):
    let after := Text.splitChars separator more
    Text.splitChars separator (front ++ [separator, ..more]) = MkPair front [after.fst, ..after.snd] :=
  match front with
    | [] =>
      let itself: (separator == separator) = True := byDecision
      rewrite Text.splitChars.eq2, itself
    | [char, ..rest] =>
      let ih := Text.splitCharsAt separator rest more (among => absent (Inr among))
      let other: (char == separator) = False := match same: char == separator with
        | False => byComputing
        | True => (absent (Inl (DecEq.sound same))).impossible
      rewrite Text.splitChars.eq2, other, ih

--| Splitting joined fields, none with the separator, gives the fields back:
--| the converse of [`Text.joinSplitChars`].
theorem Text.splitJoinChars ∀ (separator: Char) (field: List Char) (fields: List (List Char))
    (absent: ∀ (each ∈ [field, ..fields]) => separator ∉ each):
    Text.splitChars separator (Text.joinChars separator field fields) = MkPair field fields :=
  match fields with
    | [] => Text.splitCharsNone separator field (absent field (Inl byComputing))
    | [next, ..later] =>
      let ih := Text.splitJoinChars separator next later (each among => absent each (Inr among))
      let cut :=
        Text.splitCharsAt separator field (Text.joinChars separator next later) (absent field (Inl byComputing))
      rewrite ih at cut then cut

--| No field of `Text.splitChars` holds the separator.
--|
--| By recursion on the characters: a separator starts an empty field, and any other
--| character goes onto the first field of the rest.
theorem Text.splitCharsAbsent ∀ (separator: Char) (chars: List Char):
    ∀ (field ∈ [(Text.splitChars separator chars).fst, ..(Text.splitChars separator chars).snd]) => separator ∉ field :=
  match chars with
    | [] => field member =>
      match member with
        | Inl same => rewrite <- same then (among => among)
        | Inr among => among.impossible
    | [char, ..rest] =>
      let earlier := Text.splitCharsAbsent separator rest
      match split: Text.splitChars separator rest with
        | MkPair first others =>
          match same: char == separator with
            | True => field member =>
              match member with
                | Inl empty => rewrite <- empty then (among => among)
                | Inr among => earlier field among
            | False => field member =>
              match member with
                | Inl grown =>
                  rewrite <- grown then
                    (match
                      | Inl equal =>
                        let itself: (separator == separator) = True := byDecision
                        let clash := rewrite equal, itself at same then same
                        cases
                      | Inr within => earlier first (Inl byComputing) within)
                | Inr among => earlier field (Inr among)

--| A text among `Text.textsOf fields` has one of the fields as its characters.
theorem Text.memTextsOfElim ∀ (text: Text) (fields: List (List Char))
    (member: text ∈ Text.textsOf fields):
    text.toList ∈ fields :=
  match fields with
    | [field, ..later] =>
      match member with
        | Inl same => Inl (Eq.cong Text.toList same)
        | Inr among => Inr (Text.memTextsOfElim text later among)

--| Characters among `fields` make a text among `Text.textsOf fields`.
theorem Text.memTextsOfIntro ∀ (text: Text) (fields: List (List Char))
    (member: text.toList ∈ fields):
    text ∈ Text.textsOf fields :=
  match fields with
    | [field, ..later] =>
      match member with
        | Inl same => Inl (match text with | MkText chars => Eq.cong MkText same)
        | Inr among => Inr (Text.memTextsOfIntro text later among)

--| The texts of `Text.textsOf fields` are those whose characters are among
--| `fields`.
theorem Text.memTextsOf ∀ [text: Text] [fields: List (List Char)]: text ∈ Text.textsOf fields ↔ text.toList ∈ fields :=
  {
    forward = member => Text.memTextsOfElim text fields member,
    backward = member => Text.memTextsOfIntro text fields member
  }

--| No piece of `Text.splitList` holds the separator: `"a,b".splitList ','` gives "a" and "b".
--| This is the premise [`Text.splitListJoin`] asks for.
theorem Text.splitListAbsent ∀ (text: Text) (separator: Char):
    ∀ (piece ∈ text.splitList separator) => separator ∉ piece.toList :=
  piece member =>
    match text with
      | MkText chars =>
        let absent := Text.splitCharsAbsent separator chars
        match Text.splitChars separator chars with
          | MkPair first others =>
            let listed: piece ∈ [MkText first, ..Text.textsOf others] := member
            match listed with
              | Inl same => rewrite <- same then absent first (Inl byComputing)
              | Inr among => absent piece.toList (Inr (Text.memTextsOfElim piece others among))

--| A text without the separator splits into itself alone.
theorem Text.splitListNone ∀ (text: Text) (separator: Char)
    (absent: separator ∉ text.toList):
    text.splitList separator = [text] :=
  match text with | MkText chars => Eq.cong Text.splitTexts (Text.splitCharsNone separator chars absent)

--| Splitting at a separator: `before`, which has none, is the first piece,
--| and `after` is split on its own.
theorem Text.splitListAt ∀ (before after: Text) (separator: Char)
    (absent: separator ∉ before.toList):
    (before ++ Text.fromList [separator] ++ after).splitList separator = [before, ..after.splitList separator] :=
  match before, after with
    | MkText front, MkText more =>
      calc (MkText front ++ Text.fromList [separator] ++ MkText more).splitList separator
        _ = Text.splitTexts (Text.splitChars separator (front ++ [separator, ..more])) := byComputing
        _ = [MkText front, ..(MkText more).splitList separator] := rewrite Text.splitCharsAt separator front more absent

--| The empty text splits into one empty piece, not none. So no texts at all,
--| joined and split again, come back as `[""]`.
theorem Text.splitListEmpty ∀ (separator: Char): Text.splitList "" separator = [""] := byComputing

--| Splitting what was joined gives the parts back, when no part holds the
--| separator and there is at least one part. (No parts join to `""`, which
--| splits into `[""]`: [`Text.splitListEmpty`].) The converse of
--| [`Text.joinSplit`]; for a `NonEmptyList`, [`Text.splitJoin`].
theorem Text.splitListJoin ∀ (texts: List Text) (separator: Char)
    (some: texts ≠ [])
    (absent: ∀ (text ∈ texts) => separator ∉ text.toList):
    (Text.join texts separator).splitList separator = texts :=
  match texts with
    | [] => (some byComputing).impossible
    | [text] => Text.splitListNone text separator (absent text (Inl byComputing))
    | [text, next, ..later] =>
      let ih := Text.splitListJoin [next, ..later] separator (List.consNotNil next later) (each among =>
        absent each (Inr among))
      let shape: Text.join [text, next, ..later] separator
        = text ++ Text.fromList [separator] ++ Text.join [next, ..later] separator :=
        Text.ext _ _ byComputing
      rewrite shape,
          Text.splitListAt text (Text.join [next, ..later] separator) separator (absent text (Inl byComputing)),
          ih

--| Joining with a separator of one character, given as a text, is joining
--| with the character.
theorem Text.joinTextCharsSingle ∀ (separator: Char) (field: List Char) (fields: List (List Char)):
    Text.joinTextChars [separator] field fields = Text.joinChars separator field fields :=
  match fields with
    | [] => byComputing
    | [next, ..later] => Eq.cong (tail => field ++ [separator, ..tail]) (Text.joinTextCharsSingle separator next later)

--| `joinWith` with a text of one character is `join` with that character:
--| `texts.joinWith ":"` is `texts.join ':'`.
theorem Text.joinWithChar ∀ (texts: List Text) (separator: Char):
    Text.joinWith texts (Text.fromList [separator]) = Text.join texts separator :=
  match texts with
    | [] => byComputing
    | [text, ..more] => Eq.cong MkText (Text.joinTextCharsSingle separator text.toList (Text.charListsOf more))

--| [`Text.splitListJoin`] for `joinWith` and a separator of one character:
--| it proves `(names.joinWith ":").splitList ':' = names`.
theorem Text.splitListJoinWith ∀ (texts: List Text) (separator: Char)
    (some: texts ≠ [])
    (absent: ∀ (text ∈ texts) => separator ∉ text.toList):
    (Text.joinWith texts (Text.fromList [separator])).splitList separator = texts :=
  rewrite Text.joinWithChar texts separator then Text.splitListJoin texts separator some absent

--| Fields joined with no separator are their characters one after another.
theorem Text.joinTextCharsEmpty ∀ (field: List Char) (fields: List (List Char)):
    Text.joinTextChars [] field fields = List.append field (List.concat fields) :=
  match fields with
    | [] => (List.appendNil field).flipped
    | [next, ..later] => Eq.cong (List.append field) (Text.joinTextCharsEmpty next later)

--| `Text.charListsOf`, the helper `joinWith` is defined with, is mapping
--| `Text.toList`.
theorem Text.charListsOfMap ∀ (texts: List Text): Text.charListsOf texts = texts.map Text.toList := match texts with
  | [] => byComputing
  | [text, ..texts] => Eq.cong (Cons text.toList) (Text.charListsOfMap texts)

--| The characters of a concatenation are the texts' characters, one after
--| another.
theorem Text.concatToList ∀ (texts: List Text): (Text.concat texts).toList = List.concat (texts.map Text.toList) :=
  match texts with
    | [] => byComputing
    | [text, ..texts] =>
      rewrite <- Text.charListsOfMap texts then Text.joinTextCharsEmpty text.toList (Text.charListsOf texts)

--| Concatenating a list of texts with one in front is that text, then the rest
--| concatenated.
theorem Text.concatCons ∀ (first: Text) (rest: List Text): Text.concat [first, ..rest] = first ++ Text.concat rest :=
  Text.ext _ _ (rewrite Text.concatToList [first, ..rest], Text.concatToList rest)

--| Concatenating two lists of texts joined is concatenating each, then
--| appending the two texts.
theorem Text.concatAppend ∀ (first second: List Text):
    Text.concat (first ++ second) = Text.concat first ++ Text.concat second :=
  Text.ext _ _
    (rewrite Text.concatToList (first ++ second),
        Text.concatToList first,
        Text.concatToList second,
        List.mapAppend first second .toList,
        List.concatAppend (first.map .toList) (second.map .toList))

test "Text.concat" :=
  Text.concat ["ab", "", "c"] == "abc" ∧ Text.concat [] == "" ∧ Text.concat ["\u{2192}", "x"] == "\u{2192}x"

-- Lines

--| Whether a code is the line feed, 10.
def Char.isLineFeedCode: (code: Nat) → Bool := matches | 10

--| Whether a code is the carriage return, 13.
def Char.isCarriageReturnCode: (code: Nat) → Bool := matches | 13

--| A line that ended with a line feed, from its characters newest first,
--| without a carriage return just before the line feed.
def Text.endLine: (chars: List Char) → Text
  | [] => MkText []
  | [char, ..chars] =>
    MkText (List.reverseOnto (if Char.isCarriageReturnCode (Char.toNat char) then chars else [char, ..chars]) [])

--| The last line, if the text doesn't end with a line feed: kept whole.
def Text.lastLine: (line: List Char) → (lines: List Text) → List Text
  | [], acc => acc
  | [c, ..cs], acc => [MkText (List.reverseOnto [c, ..cs] []), ..acc]

--| The lines of the characters, after the current line's characters
--| (`line`, newest first) and the finished lines (`acc`, newest first).
@[tailrec]
def Text.linesFrom (line: List Char) (acc: List Text): (chars: List Char) → List Text
  | [] => List.reverseOnto (Text.lastLine line acc) []
  | [char, ..chars] =>
    if Char.isLineFeedCode (Char.toNat char) then Text.linesFrom [] [Text.endLine line, ..acc] chars
    else Text.linesFrom [char, ..line] acc chars

--| The lines of a text, without their line endings, as Rust's `str:: lines`
--| gives them. A line ends with a line feed, or a carriage return and a line
--| feed; the last line's ending is optional, so "a\nb" and "a\nb\n" both
--| give ["a", "b"], "" gives [], and "\n" gives [""]. A carriage return
--| anywhere else is kept. These are the lines `IO.readLine` would give.
def Text.lines (text: Text): List Text := Text.linesFrom [] [] (Text.toList text)

--| Every remaining line of input, in order, as `IO.readLine` would give them.
--| Total: the input is read all at once.
def IO.readAllLines(): {IO} List Text := IO.readAll().lines

-- What `Text.lines` does, as lemmas. The lines of a chunk that ends with a
-- line feed don't depend on what follows it, and a line with no carriage
-- return in it is its characters; a carriage return is where the lines stop
-- being the characters: "a\r\n" and "a\n" both give "a".

--| A carriage return before a line feed is part of the line ending, not of the
--| line: "a\r\nb\r" has the lines "a" and "b\r" (nothing follows the last).
theorem Text.linesCarriageReturnExample: "a\r\nb\r".lines = ["a", "b\r"] := byComputing

--| A line feed after a final line feed is an empty line; a carriage return
--| alone, after one, is a line of its own.
theorem Text.linesFinalBreaksExample: "a\n\r\n".lines = ["a", ""] ∧ "a\n\r".lines = ["a", "\r"] :=
  Both byComputing byComputing

--| `Char.isLineFeedCode` holds of the code 10 only.
theorem Char.lineFeedCodeIs ∀ (code: Nat) (h: Char.isLineFeedCode code = True): code = 10 := match code with
  | 10 => byComputing

--| `Char.isCarriageReturnCode` holds of the code 13 only.
theorem Char.carriageReturnCodeIs ∀ (code: Nat) (h: Char.isCarriageReturnCode code = True): code = 13 := match code with
  | 13 => byComputing

--| A space or a tab is neither a line feed nor a carriage return.
theorem Text.spaceTabPlain ∀ (char: Char)
    (h: (char == ' ' ∨ char == '\t') = True):
    Char.isLineFeedCode (Char.toNat char) = False ∧ Char.isCarriageReturnCode (Char.toNat char) = False :=
  match h with | Inl left | Inr left => rewrite left.read then Both byComputing byComputing

--| `Text.linesFrom` keeps its finished lines apart from the line it is on:
--| the finished lines (`acc`, newest first) come first, in order.
theorem Text.linesFromAcc ∀ (chars line: List Char) (acc: List Text):
    Text.linesFrom line acc chars = List.append (List.reverseOnto acc []) (Text.linesFrom line [] chars) :=
  match chars, line with
    | [], [] => rewrite List.appendNil (List.reverseOnto acc [])
    | [], [c, ..cs] => List.reverseOntoAppend acc [MkText (List.reverseOnto [c, ..cs] [])]
    | [char, ..chars], line =>
      match Char.isLineFeedCode (Char.toNat char) with
        | True =>
          rewrite Text.linesFromAcc chars [] [Text.endLine line, ..acc],
              Text.linesFromAcc chars [] [Text.endLine line],
              List.reverseOntoAppend acc [Text.endLine line],
              List.appendAssoc (List.reverseOnto acc []) [Text.endLine line] (Text.linesFrom [] [] chars)
        | False => Text.linesFromAcc chars [char, ..line] acc

theorem Text.linesFromAppend ∀ (front line: List Char) (acc: List Text) (rest: List Char):
    Text.linesFrom line acc (front ++ ['\n'] ++ rest)
      = Text.linesFrom line acc (front ++ ['\n']) ++ Text.linesFrom [] [] rest :=
  match front with
    | [] => Text.linesFromAcc rest [] [Text.endLine line, ..acc]
    | [char, ..chars] =>
      match Char.isLineFeedCode (Char.toNat char) with
        | True => Text.linesFromAppend chars [] [Text.endLine line, ..acc] rest
        | False => Text.linesFromAppend chars [char, ..line] acc rest

--| The lines of a text are the lines of its part up to a line feed, then
--| the lines of the rest: a line feed ends a line whatever came before it.
--| The split is exact, with nothing assumed of either part.
theorem Text.linesAppend ∀ (front rest: List Char):
    Text.lines (MkText (front ++ ['\n'] ++ rest)) = Text.lines (MkText (front ++ ['\n'])) ++ Text.lines (MkText rest) :=
  Text.linesFromAppend front [] [] rest

theorem Text.linesFromLine: ∀ (front: List Char) => List.All (c => Char.isLineFeedCode (Char.toNat c) = False) front
      → ∀ (line: List Char) (acc: List Text) (rest: List Char) => Text.linesFrom line acc (front ++ ['\n'] ++ rest)
        = Text.linesFrom [] [Text.endLine (List.reverseOnto front line), ..acc] rest
  | [], none, line, acc, rest => byComputing
  | [char, ..chars], Both notFeed others, line, acc, rest =>
    rewrite notFeed then Text.linesFromLine chars others [char, ..line] acc rest

--| The first line of a text with a line feed: the characters before the
--| first line feed (less a carriage return just before it, as
--| [`Text.endLine`] takes it off), then the lines of the rest.
theorem Text.linesLine ∀ (front rest: List Char)
    (noFeed: List.All (c => Char.isLineFeedCode (Char.toNat c) = False) front):
    Text.lines (MkText (front ++ ['\n'] ++ rest)) = [Text.endLine (List.reverse front), ..Text.lines (MkText rest)] :=
  Eq.trans (Text.linesFromLine front noFeed [] [] rest) (Text.linesFromAcc rest [] [Text.endLine (List.reverse front)])

theorem Text.endLinePlain ∀ (middle: List Char)
    (plain: List.All
      (c => Char.isLineFeedCode (Char.toNat c) = False ∧ Char.isCarriageReturnCode (Char.toNat c) = False)
      middle):
    Text.endLine (List.reverseOnto middle []) = MkText middle :=
  match e: List.reverseOnto middle [] with
    | [] => Eq.cong MkText (Eq.flipped (Eq.trans (Eq.flipped (List.reverseOntoTwice middle [])) (rewrite e)))
    | [char, ..chars] =>
      let member: char ∈ List.reverseOnto middle [] := rewrite e then Inl byComputing
      let inMiddle: char ∈ middle :=
        Or.elim ((List.memReverseOnto char middle []).forward member) (found => found) .impossible
      match List.allMem _ char middle plain inMiddle with
        | Both notFeed notReturn =>
          rewrite notReturn then
            Eq.cong MkText (Eq.trans (Eq.cong (l => List.reverseOnto l []) e.flipped) (List.reverseOntoTwice middle []))

--| A line of plain characters (no line feed, no carriage return) ended by a
--| line feed is exactly those characters: it is the text's first line, and
--| the lines of the rest follow.
theorem Text.linesPlainLine ∀ (middle rest: List Char)
    (plain: List.All
      (c => Char.isLineFeedCode (Char.toNat c) = False ∧ Char.isCarriageReturnCode (Char.toNat c) = False)
      middle):
    Text.lines (MkText (middle ++ ['\n'] ++ rest)) = [MkText middle, ..Text.lines (MkText rest)] :=
  Eq.trans
    (Text.linesLine middle rest (List.allImplies _ _ (c both => both.left) middle plain))
    (Eq.cong (l => [l, ..Text.lines (MkText rest)]) (Text.endLinePlain middle plain))

--| The same, ended by a carriage return and a line feed: the carriage return
--| is not part of the line.
theorem Text.linesPlainLineReturn ∀ (middle rest: List Char)
    (plain: List.All
      (c => Char.isLineFeedCode (Char.toNat c) = False ∧ Char.isCarriageReturnCode (Char.toNat c) = False)
      middle):
    Text.lines (MkText (middle ++ ['\r', '\n'] ++ rest)) = [MkText middle, ..Text.lines (MkText rest)] :=
  let noFeed: List.All (c => Char.isLineFeedCode (Char.toNat c) = False) (middle ++ ['\r']) :=
    List.allAppend _ middle ['\r'] (List.allImplies _ _ (c both => both.left) middle plain) (Both byComputing ())
  let endsPlain: Text.endLine (List.reverse (middle ++ ['\r'])) = MkText middle :=
    Eq.trans
      (Eq.cong Text.endLine (List.reverseAppend middle ['\r']))
      (Eq.cong MkText (List.reverseOntoTwice middle []))
  calc (MkText (middle ++ ['\r', '\n', ..rest])).lines
    _ = (MkText ((middle ++ ['\r']) ++ ['\n', ..rest])).lines :=
      Eq.cong (l => Text.lines (MkText l)) (Eq.flipped (List.appendAssoc middle ['\r'] ['\n', ..rest]))
    _ = [Text.endLine (middle ++ ['\r']).reverse, ..(MkText rest).lines] :=
      Text.linesLine (middle ++ ['\r']) rest noFeed
    _ = [MkText middle, ..(MkText rest).lines] := Eq.cong (e => [e, ..Text.lines (MkText rest)]) endsPlain

theorem Text.linesFromNoFeed: ∀ (chars: List Char) => List.All (c => Char.isLineFeedCode (Char.toNat c) = False) chars
      → ∀ (line: List Char) (acc: List Text) => Text.linesFrom line acc chars
        = List.reverseOnto (Text.lastLine (List.reverseOnto chars line) acc) []
  | [], none, line, acc => byComputing
  | [char, ..chars], Both notFeed others, line, acc =>
    rewrite notFeed then Text.linesFromNoFeed chars others [char, ..line] acc

--| A text with no line feed that isn't empty is one line, whole, carriage
--| returns and all (the empty text has no lines).
theorem Text.linesNoFeed ∀ (first: Char) (chars: List Char)
    (noFeed: List.All (c => Char.isLineFeedCode (Char.toNat c) = False) [first, ..chars]):
    Text.lines (MkText [first, ..chars]) = [MkText [first, ..chars]] :=
  let flowed := Text.linesFromNoFeed [first, ..chars] noFeed [] []
  let member: first ∈ List.reverseOnto [first, ..chars] [] :=
    (List.memReverseOnto first [first, ..chars] []).backward (Inl (Inl byComputing))
  match e: List.reverseOnto [first, ..chars] [] with
    | [last, ..rest] =>
      Eq.trans flowed
        (Eq.cong
          (l => [MkText l])
          (Eq.trans (Eq.cong (l => List.reverseOnto l []) e.flipped) (List.reverseOntoTwice chars [first])))

--| The characters of lines, each followed by a line feed. [`Text.lines`] reads
--| them back: [`Text.linesUnlines`].
def Text.unlinesChars (lines: List Text): List Char :=
  lines.foldRight [] (line acc => Text.toList line ++ ['\n'] ++ acc)

theorem Text.unlinesAppend ∀ (xs ys: List Text):
    Text.unlinesChars (xs ++ ys) = Text.unlinesChars xs ++ Text.unlinesChars ys :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      Eq.trans
        (Eq.cong (l => Text.toList x ++ ['\n', ..l]) (Text.unlinesAppend xs ys))
        (Eq.flipped (List.appendAssoc (Text.toList x) ['\n', ..Text.unlinesChars xs] (Text.unlinesChars ys)))

theorem Text.endLineNoReturn ∀ (line: List Char)
    (none: List.All (c => Char.isCarriageReturnCode (Char.toNat c) = False) line):
    Text.endLine line = MkText (List.reverseOnto line []) :=
  match line, none with
    | [], none => byComputing
    | [char, ..chars], Both notReturn others => rewrite notReturn

theorem Text.unlinesFrom: ∀ (front: List Char) => List.All (c => Char.isCarriageReturnCode (Char.toNat c) = False) front
      → ∀ (line: List Char) => List.All (c => Char.isCarriageReturnCode (Char.toNat c) = False) line
        → Text.unlinesChars (Text.linesFrom line [] (front ++ ['\n'])) = List.reverseOnto line [] ++ front ++ ['\n']
  | [], none, line, noReturn => rewrite Text.endLineNoReturn line noReturn
  | [char, ..chars], Both notReturn others, line, noReturn =>
    match c: Char.isLineFeedCode (Char.toNat char) with
      | True =>
        let isFeed: char = '\n' := Char.ext char '\n' (Char.lineFeedCodeIs _ c)
        rewrite isFeed,
            Text.linesFromAcc (chars ++ ['\n']) [] [Text.endLine line],
            Text.unlinesAppend [Text.endLine line] (Text.linesFrom [] [] (chars ++ ['\n'])),
            Text.unlinesFrom chars others [] (),
            Text.endLineNoReturn line noReturn then
          List.appendAssoc (List.reverseOnto line []) ['\n'] (chars ++ ['\n'])
      | False =>
        rewrite Text.unlinesFrom chars others [char, ..line] (Both notReturn noReturn),
            List.reverseOntoAppend line [char] then
          List.appendAssoc (List.reverseOnto line []) [char] (chars ++ ['\n'])

--| A text with no carriage return that ends with a line feed is its lines,
--| each followed by a line feed: the lines lose nothing.
theorem Text.unlinesLines ∀ (front: List Char)
    (noReturn: List.All (c => Char.isCarriageReturnCode (Char.toNat c) = False) front):
    Text.unlinesChars (Text.lines (MkText (front ++ ['\n']))) = front ++ ['\n'] :=
  Text.unlinesFrom front noReturn [] ()

theorem Text.linesFromUnterminated ∀ (last: Char)
    (notFeed: Char.isLineFeedCode (Char.toNat last) = False)
    (notReturn: Char.isCarriageReturnCode (Char.toNat last) = False)
    (front line: List Char) (acc: List Text):
    Text.linesFrom line acc (front ++ [last]) = Text.linesFrom line acc (front ++ [last, '\n']) :=
  match front with
    | [] => rewrite notFeed, notReturn
    | [char, ..chars] =>
      match Char.isLineFeedCode (Char.toNat char) with
        | True => Text.linesFromUnterminated last notFeed notReturn chars [] [Text.endLine line, ..acc]
        | False => Text.linesFromUnterminated last notFeed notReturn chars [char, ..line] acc

--| A last line without its line feed gives the same lines as with one, if
--| its last character isn't a carriage return (one there is dropped before
--| a line feed, but kept when nothing follows).
theorem Text.linesUnterminated ∀ (front: List Char) (last: Char)
    (notFeed: Char.isLineFeedCode (Char.toNat last) = False)
    (notReturn: Char.isCarriageReturnCode (Char.toNat last) = False):
    Text.lines (MkText (front ++ [last])) = Text.lines (MkText (front ++ [last, '\n'])) :=
  Text.linesFromUnterminated last notFeed notReturn front [] []

-- The lines of joined lines.

--| Characters with no line feed among them, as [`Text.linesLine`] asks for them.
theorem Text.noLineFeeds ∀ (chars: List Char)
    (absent: '\n' ∉ chars):
    List.All (c => Char.isLineFeedCode (Char.toNat c) = False) chars :=
  List.allOfMem _ chars (char among =>
    match feed: Char.isLineFeedCode (Char.toNat char) with
      | False => byComputing
      | True =>
        let isFeed: char = '\n' := Char.ext char '\n' (Char.lineFeedCodeIs _ feed)
        (absent (rewrite <- isFeed then among)).impossible)

--| A line that doesn't end with a carriage return loses nothing when a line
--| feed ends it.
theorem Text.endLineReverse ∀ (chars: List Char)
    (noReturn: chars.reverse.head ≠ Some '\r'):
    Text.endLine chars.reverse = MkText chars :=
  let twice: List.reverseOnto chars.reverse [] = chars := List.reverseReverse chars
  match backwards: chars.reverse with
    | [] => rewrite <- twice
    | [last, ..before] =>
      let other: Char.isCarriageReturnCode (Char.toNat last) = False :=
        match feed: Char.isCarriageReturnCode (Char.toNat last) with
          | False => byComputing
          | True =>
            let isReturn: last = '\r' := Char.ext last '\r' (Char.carriageReturnCodeIs _ feed)
            (noReturn (rewrite isReturn)).impossible
      rewrite other then Eq.cong MkText twice

--| Lines written each with a line feed after it are read back by
--| [`Text.lines`], when no line holds a line feed or ends with a carriage
--| return (which would be taken for part of the line ending). A carriage
--| return elsewhere in a line is kept. The converse of [`Text.unlinesLines`];
--| for lines with line feeds between them only, [`Text.linesJoin`].
theorem Text.linesUnlines ∀ (lines: List Text)
    (plain: ∀ (line ∈ lines) => '\n' ∉ line.toList ∧ line.toList.reverse.head ≠ Some '\r'):
    Text.lines (MkText (Text.unlinesChars lines)) = lines :=
  match lines with
    | [] => byComputing
    | [line, ..more] =>
      let ih := Text.linesUnlines more (each among => plain each (Inr among))
      let here := plain line (Inl byComputing)
      calc Text.lines (MkText (Text.unlinesChars [line, ..more]))
        _ = Text.lines (MkText (line.toList ++ ['\n'] ++ Text.unlinesChars more)) := byComputing
        _ = [Text.endLine line.toList.reverse, ..Text.lines (MkText (Text.unlinesChars more))] :=
          Text.linesLine line.toList (Text.unlinesChars more) (Text.noLineFeeds line.toList here.left)
        _ = [line, ..more] := rewrite Text.endLineReverse line.toList here.right, ih

--| Lines joined with a line feed between each two, none after the last, are
--| read back by [`Text.lines`]. Those before the last are as in
--| [`Text.linesUnlines`]. The last holds no line feed and isn't empty, since
--| an empty one after a line feed is no line (`["a", ""]` joins to `"a\n"`,
--| whose lines are `["a"]`, and `[""]` to `""`, which has none); it may end
--| with a carriage return, which is kept where no line feed follows.
--| The proof goes down `front`, taking one line off the joined text at each step.
theorem Text.linesJoin ∀ (front: List Text) (last: Text)
    (plain: ∀ (line ∈ front) => '\n' ∉ line.toList ∧ line.toList.reverse.head ≠ Some '\r')
    (noFeed: '\n' ∉ last.toList)
    (some: last ≠ ""):
    Text.lines (Text.join (front ++ [last]) '\n') = front ++ [last] :=
  match front with
    | [] =>
      match last with
        | MkText [] => (some byComputing).impossible
        | MkText [first, ..chars] => Text.linesNoFeed first chars (Text.noLineFeeds [first, ..chars] noFeed)
    | [line, ..more] =>
      let ih := Text.linesJoin more last (each among => plain each (Inr among)) noFeed some
      let here := plain line (Inl byComputing)
      let shape: (Text.join [line, ..more ++ [last]] '\n').toList
        = line.toList ++ ['\n'] ++ (Text.join (more ++ [last]) '\n').toList :=
        match more with
          | [] => byComputing
          | [next, ..later] => byComputing
      calc Text.lines (Text.join [line, ..more ++ [last]] '\n')
        _ = Text.lines (MkText (line.toList ++ ['\n'] ++ (Text.join (more ++ [last]) '\n').toList)) :=
          Eq.cong Text.lines (Text.ext _ _ shape)
        _ = [Text.endLine line.toList.reverse, ..Text.lines (Text.join (more ++ [last]) '\n')] :=
          Text.linesLine line.toList _ (Text.noLineFeeds line.toList here.left)
        _ = [line, ..more ++ [last]] := rewrite Text.endLineReverse line.toList here.right, ih

-- Prefixes, suffixes and substrings. Characters are Unicode scalar values, as
-- in `Text.length`. The main text comes first, then the prefix, suffix,
-- needle or separator, so `line.stripPrefix "L"`, `line |> Text.stripPrefix
-- "L"` and `Text.stripPrefix line "L"` all mean the same.

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The first `count` characters of the text (all of it if it is shorter); with `Text.drop`, the whole text ([`Text.takeAppendDrop`]).
def Text.take (text: Text) (count: Nat): Text := text.toList.take count |> Text.fromList

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The text without its first `count` characters (empty if it is shorter).
def Text.drop (text: Text) (count: Nat): Text := text.toList.drop count |> Text.fromList

--| The rest of the characters after the prefix `p`, if they start with it:
--| [`List.stripPrefixBy`] comparing characters with [`Text.sameChar`].
--| The empty prefix gives `Some ys`.
def Text.stripPrefixChars (prefix chars: List Char): Option (List Char) := List.stripPrefixBy chars prefix Text.sameChar

--| The rest of `text` after `prefix`, or `None` if `text` doesn't start with it
--| ([`Text.stripPrefixAppend`], [`Text.stripPrefixSome`]). The empty prefix gives `Some text`.
def Text.stripPrefix (text prefix: Text): Option Text :=
  Text.stripPrefixChars prefix.toList text.toList |> .map Text.fromList

--| The text without its ending `suffix`, or `None` if it doesn't end with it
--| ([`Text.stripSuffixSome`]).
def Text.stripSuffix (text suffix: Text): Option Text :=
  Text.stripPrefixChars suffix.toList.reverse text.toList.reverse |> .map (.reverse |> Text.fromList)

--| Whether `text` starts with `prefix` ([`Text.startsWithAppend`]).
def Text.startsWith (text prefix: Text): Bool := Text.startsWithChars prefix.toList text.toList

--| Whether `text` ends with `suffix`.
def Text.endsWith (text suffix: Text): Bool := Text.startsWithChars suffix.toList.reverse text.toList.reverse

--| The loop of `Text.splitOnce`, reading the characters. `before` is what was
--| passed over, newest first.
@[tailrec]
def Text.splitOnceLoop (sep before: List Char): (chars: List Char) → Option (Pair Text Text)
  | [] => None
  | [char, ..chars] =>
    match Text.stripPrefixChars sep [char, ..chars] with
      | Some rest => Some (MkText (List.reverseOnto before []), MkText rest)
      | None => Text.splitOnceLoop sep [char, ..before] chars

--| The text before the first occurrence of `sep` and the text after it, or
--| `None` if `sep` doesn't occur: `"line 3, column 9: x".splitOnce ", column "`
--| is `Some ("line 3", "9: x")`, and `"ab".splitOnce "-"` is `None`. Like
--| [`Text.splitOn`], an empty separator doesn't split: the result is `None`.
def Text.splitOnce (text sep: Text): Option (Pair Text Text) := match sep.toList with
  | [] => None
  | chars => Text.splitOnceLoop chars [] text.toList

-- Lemmas

theorem Text.sameCharRefl ∀ (c: Char): Text.sameChar c c = True := Nat.equalRefl (Char.toNat c)

--| [`Text.splitOnceLoop`] stops at the first mark: `chars` has none.
theorem Text.splitOnceLoopAtMark ∀ (mark: Char) (passed chars after: List Char)
    (absent: Text.containsChars [mark] chars = False):
    Text.splitOnceLoop [mark] passed (chars ++ [mark, ..after])
      = Some (Text.fromList (List.reverseOnto passed chars), Text.fromList after) :=
  match chars with
    | [] => rewrite Text.sameCharRefl mark
    | [c, ..cs] =>
      match same: Text.sameChar mark c, absent with
        | True, absent => cases
        | False, absent => Text.splitOnceLoopAtMark mark [c, ..passed] cs after absent

--| Two texts with a character between them, which the first hasn't got,
--| come apart as they were put together, whatever the second holds.
theorem Text.splitOnceAtMark ∀ (mark: Char) (before after: Text)
    (absent: before.contains (Text.fromList [mark]) = False):
    (before ++ Text.fromList [mark] ++ after).splitOnce (Text.fromList [mark]) = Some (before, after) :=
  match before, after with | MkText before, MkText after => Text.splitOnceLoopAtMark mark [] before after absent

theorem Text.stripPrefixCharsAppend ∀ (t p: List Char): Text.stripPrefixChars p (List.append p t) = Some t :=
  List.stripPrefixByAppend Text.sameChar Text.sameCharRefl p t

theorem Text.stripPrefixAppend ∀ (p t: Text): Text.stripPrefix (Text.append p t) p = Some t :=
  Eq.trans
    (Eq.cong (.map Text.fromList) (Text.stripPrefixCharsAppend (Text.toList t) (Text.toList p)))
    (Eq.cong Some (Text.fromToList t))

--| Comparing characters with `Text.sameChar` is comparing them with `==`.
--| Use it to read `Text.stripPrefixChars` and `Text.startsWithChars`, which
--| compare by code, as if they used `==`.
theorem Text.sameCharEq ∀ (c d: Char): Text.sameChar c d = (c == d) := match same: Text.sameChar c d with
  | True => byComputing
  | False =>
    match equal: c == d with
      | False => byComputing

--| The direction of [`Text.stripPrefixCharsSome`] that reads a result: when
--| stripping `p` from `ys` leaves `rest`, `ys` is `p` followed by `rest`.
theorem Text.stripPrefixCharsForward ∀ (p ys: List Char) [rest: List Char]
    (h: Text.stripPrefixChars p ys = Some rest):
    ys = List.append p rest :=
  List.stripPrefixByForward Text.sameChar Text.sameCharSound ys p h

--| The characters after the prefix `p` are `rest` exactly when the list is
--| `p` followed by `rest`: `Text.stripPrefixChars p ys = Some rest ↔ ys = p ++ rest`.
theorem Text.stripPrefixCharsSome ∀ (p ys rest: List Char):
    Text.stripPrefixChars p ys = Some rest ↔ ys = List.append p rest :=
  { forward = Text.stripPrefixCharsForward p ys, backward = e => rewrite e then Text.stripPrefixCharsAppend rest p }

--| Texts are equal exactly when their character lists are: `Text.fromList a == Text.fromList b`
--| is `a == b`. Use it to move a `Bool` equation between a text and its characters.
theorem Text.fromListEq [a b: List Char]: (Text.fromList a == Text.fromList b) = (a == b) := match same: a == b with
  | True => byComputing
  | False =>
    match equal: Text.fromList a == Text.fromList b with
      | False => byComputing

--| `text` after `prefix` is `rest` exactly when `text` is `prefix` followed by
--| `rest`: `text.stripPrefix prefix = Some rest ↔ text = Text.append prefix rest`.
--| Use it to turn a `stripPrefix` result into an equation about the text, or the
--| reverse. `Text.stripPrefixAppend` is its `backward` direction at
--| `text = Text.append prefix rest`.
--| Example: `(Text.stripPrefixSome "L68" "L" "68").backward byComputing` proves
--| `"L68".stripPrefix "L" = Some "68"`.
theorem Text.stripPrefixSome ∀ (text prefix rest: Text):
    Text.stripPrefix text prefix = Some rest ↔ text = Text.append prefix rest :=
  {
    forward = h =>
      match found: Text.stripPrefixChars (Text.toList prefix) (Text.toList text) with
        | Some chars =>
          Text.ext text
            (Text.append prefix rest)
            (rewrite Text.stripPrefixCharsForward _ _ found, (Option.someInjective h).flipped),
    backward = e => rewrite e then Text.stripPrefixAppend prefix rest
  }

--| `text` without its ending `suffix` is `rest` exactly when `text` is `rest`
--| followed by `suffix`: `text.stripSuffix suffix = Some rest ↔ text = Text.append rest suffix`.
--| Use it to turn a `stripSuffix` result into an equation about the text, or the
--| reverse. Example: `(Text.stripSuffixSome "L68" "68" "L").backward byComputing` proves
--| `"L68".stripSuffix "68" = Some "L"`.
theorem Text.stripSuffixSome ∀ (text suffix rest: Text):
    Text.stripSuffix text suffix = Some rest ↔ text = Text.append rest suffix :=
  {
    forward = h =>
      match found: Text.stripPrefixChars (List.reverse (Text.toList suffix)) (List.reverse (Text.toList text)) with
        | Some chars =>
          Text.ext text
            (Text.append rest suffix)
            (Eq.trans
              (Eq.flipped (List.reverseReverse (Text.toList text)))
              (rewrite Text.stripPrefixCharsForward _ _ found,
                  Eq.flipped (Option.someInjective h),
                  List.reverseAppend (List.reverse (Text.toList suffix)) chars,
                  List.reverseReverse (Text.toList suffix))),
    backward = e =>
      rewrite e,
          List.reverseAppend (Text.toList rest) (Text.toList suffix),
          Text.stripPrefixCharsAppend (List.reverse (Text.toList rest)) (List.reverse (Text.toList suffix)),
          List.reverseReverse (Text.toList rest),
          Text.fromToList rest
  }

--| `stripPrefix` as a computation on the text: if the first `prefix.length`
--| characters are `prefix`, the rest follows; otherwise there is no result.
--| Use it when the other side of the proof is written with `take` and `drop`;
--| [`Text.stripPrefixSome`] is the form for reasoning about the equation.
theorem Text.stripPrefixTake ∀ (text prefix: Text):
    Text.stripPrefix text prefix
      = (if Text.take text (Text.length prefix) == prefix then Some (Text.drop text (Text.length prefix)) else None) :=
  match same: Text.take text (Text.length prefix) == prefix with
    | True =>
      (Text.stripPrefixSome text prefix (Text.drop text (Text.length prefix))).backward
        (Eq.trans
          (Eq.flipped (Text.takeAppendDrop text (Text.length prefix)))
          (Eq.cong (front => Text.append front (Text.drop text (Text.length prefix))) same.read))
    | False =>
      match found: Text.stripPrefix text prefix with
        | None => byComputing
        | Some rest =>
          Void.impossible
            (same.read
              (Text.ext _ _
                (rewrite (Text.stripPrefixSome text prefix rest).forward found then
                  List.takeAppendLength (Text.toList prefix) (Text.toList rest) _ byComputing)))

--| `stripSuffix` as a computation on the text: if the last `suffix.length`
--| characters are `suffix`, the characters before them are the result;
--| otherwise there is none. Use it when the other side of the proof is written
--| with `take` and `drop`; [`Text.stripSuffixSome`] is the form for reasoning
--| about the equation.
theorem Text.stripSuffixDrop ∀ (text suffix: Text):
    Text.stripSuffix text suffix
      = (if Text.drop text (Text.length text - Text.length suffix) == suffix then
           Some (Text.take text (Text.length text - Text.length suffix))
         else None) :=
  match same: Text.drop text (Text.length text - Text.length suffix) == suffix with
    | True =>
      (Text.stripSuffixSome text suffix (Text.take text (Text.length text - Text.length suffix))).backward
        (Eq.trans
          (Eq.flipped (Text.takeAppendDrop text (Text.length text - Text.length suffix)))
          (Eq.cong (back => Text.append (Text.take text (Text.length text - Text.length suffix)) back) same.read))
    | False =>
      match found: Text.stripSuffix text suffix with
        | None => byComputing
        | Some rest =>
          Void.impossible
            (same.read
              (rewrite (Text.stripSuffixSome text suffix rest).forward found then
                Text.ext _ _
                  (List.dropAppendLength
                    (Text.toList rest)
                    (Text.toList suffix) _
                    (rewrite Text.lengthAppend rest suffix then arithmetic))))

theorem Text.startsWithCharsAppend ∀ (t p: List Char): Text.startsWithChars p (List.append p t) = True := match p with
  | [] => byComputing
  | [c, ..ps] =>
    Eq.trans
      (Eq.cong (b => if b then Text.startsWithChars ps (List.append ps t) else False) (Text.sameCharRefl c))
      (Text.startsWithCharsAppend t ps)

--| Characters that start with `prefix` are `prefix` followed by a rest:
--| `Text.startsWithChars prefix chars = True` gives some `rest` with
--| `chars = prefix ++ rest`.
theorem Text.startsWithCharsRest ∀ (prefix chars: List Char)
    (starts: Text.startsWithChars prefix chars = True):
    ∃ (rest: List Char) => chars = List.append prefix rest :=
  match prefix, chars with
    | [], chars => Witness chars byComputing
    | [p, ..ps], [y, ..ys] =>
      match same: Text.sameChar p y with
        | True =>
          let more: Text.startsWithChars ps ys = True :=
            Eq.trans (Eq.cong (b => if b then Text.startsWithChars ps ys else False) same).flipped starts
          match Text.startsWithCharsRest ps ys more with
            | Witness rest eq =>
              Witness rest
                (Eq.trans (Eq.cong (head => [head, ..ys]) (Text.sameCharSound p y same).flipped) (Eq.cong (Cons p) eq))

--| A character after which the list continues starts with the same one as the whole list:
--| `startsWithChars [mark]` of `ys ++ zs` is of `ys`, for a `ys` that isn't empty.
theorem Text.startsWithCharsHead ∀ (mark: Char) (ys zs: List Char)
    (filled: ys.isEmpty = False):
    Text.startsWithChars [mark] (ys ++ zs) = Text.startsWithChars [mark] ys :=
  match ys with | [y, ..more] => byComputing

--| Two characters that are both or neither `p` compare with it alike.
theorem Text.sameCharAlike ∀ (p x y: Char) (alike: x = p ↔ y = p): Text.sameChar p x = Text.sameChar p y :=
  Bool.eqOf _ _ (same => rewrite alike.forward (Text.sameCharSound p x same).flipped then Text.sameCharRefl p) (same =>
    rewrite alike.backward (Text.sameCharSound p y same).flipped then Text.sameCharRefl p)

--| Two ways to change characters that change the same ones to each character
--| of `prefix` give texts that start with it alike.
theorem Text.startsWithCharsAlike ∀ (prefix chars: List Char) (f g: Char → Char)
    (alike: ∀ (p ∈ prefix) (char: Char) => f char = p ↔ g char = p):
    Text.startsWithChars prefix (chars.map f) = Text.startsWithChars prefix (chars.map g) :=
  match prefix, chars with
    | [], _ => byComputing
    | [_, .._], [] => byComputing
    | [p, ..ps], [char, ..rest] =>
      let first := Text.sameCharAlike p (f char) (g char) (alike p (Inl byComputing) char)
      let more := Text.startsWithCharsAlike ps rest f g (q isIn => alike q (Inr isIn))
      rewrite first, more

--| They contain the characters of `needle` alike.
theorem Text.containsCharsAlike ∀ (needle chars: List Char) (f g: Char → Char)
    (alike: ∀ (p ∈ needle) (char: Char) => f char = p ↔ g char = p):
    Text.containsChars needle (chars.map f) = Text.containsChars needle (chars.map g) :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let here := Text.startsWithCharsAlike needle [char, ..rest] f g alike
      rewrite here, Text.containsCharsAlike needle rest f g alike

--| If the one makes `other` of the characters, so does the other.
theorem Text.eqCharsAlike ∀ (other chars: List Char) (f g: Char → Char)
    (alike: ∀ (p ∈ other) (char: Char) => f char = p ↔ g char = p):
    chars.map f = other → chars.map g = other :=
  same =>
    match other, chars with
      | [], [] => byComputing
      | [p, ..ps], [char, ..rest] =>
        let first := (alike p (Inl byComputing) char).forward (List.consInjectiveHead same)
        let more := Text.eqCharsAlike ps rest f g (q isIn => alike q (Inr isIn)) (Eq.cong List.tailOf same)
        rewrite first, more

--| A digit is not equal to a character that isn't one, the digit on the left.
theorem Char.beqFalseOfDigit ∀ (char other: Char)
    (digit: char.isAsciiDigit = True)
    (notDigit: other.isAsciiDigit = False):
    (char == other) = False :=
  DecEq.falseOfNe (same =>
    Bool.falseNotTrue
      (calc False
        _ = other.isAsciiDigit := notDigit.flipped
        _ = char.isAsciiDigit := (Eq.cong Char.isAsciiDigit same).flipped
        _ = True := digit))

--| [`Char.beqFalseOfDigit`] with the digit on the right.
theorem Char.beqFalseOfDigitRight ∀ (other char: Char)
    (notDigit: other.isAsciiDigit = False)
    (digit: char.isAsciiDigit = True):
    (other == char) = False :=
  DecEq.falseOfNe (same =>
    Bool.falseNotTrue
      (calc False
        _ = other.isAsciiDigit := notDigit.flipped
        _ = char.isAsciiDigit := Eq.cong Char.isAsciiDigit same
        _ = True := digit))

theorem Text.startsWithAppend ∀ (p t: Text): Text.startsWith (Text.append p t) p = True :=
  Text.startsWithCharsAppend (Text.toList t) (Text.toList p)

--| `text` starts with `prefix` exactly when it is `prefix` followed by some
--| rest: `Text.startsWith text prefix = True ↔ ∃ rest, text = prefix ++ rest`.
theorem Text.startsWithSome ∀ (text prefix: Text):
    Text.startsWith text prefix = True ↔ ∃ (rest: Text) => text = Text.append prefix rest :=
  {
    forward = starts =>
      match Text.startsWithCharsRest (Text.toList prefix) (Text.toList text) starts with
        | Witness rest same =>
          Witness (Text.fromList rest) (Text.ext text (Text.append prefix (Text.fromList rest)) same),
    backward = match
      | Witness rest same => rewrite same then Text.startsWithCharsAppend (Text.toList rest) (Text.toList prefix)
  }

--| Characters that end with `suffix` are some front followed by `suffix`:
--| `Text.startsWithChars suffix.reverse chars.reverse = True` gives some
--| `front` with `chars = front ++ suffix`.
theorem Text.endsWithCharsRest ∀ (suffix chars: List Char)
    (starts: Text.startsWithChars (List.reverse suffix) (List.reverse chars) = True):
    ∃ (front: List Char) => chars = List.append front suffix :=
  match Text.startsWithCharsRest (List.reverse suffix) (List.reverse chars) starts with
    | Witness rest same =>
      Witness
        (List.reverse rest)
        (calc chars
          _ = List.reverse (List.reverse chars) := (List.reverseReverse chars).flipped
          _ = List.reverse (List.append (List.reverse suffix) rest) := Eq.cong List.reverse same
          _ = List.append (List.reverse rest) (List.reverse (List.reverse suffix)) :=
            List.reverseAppend (List.reverse suffix) rest
          _ = List.append (List.reverse rest) suffix :=
            Eq.cong (z => List.append (List.reverse rest) z) (List.reverseReverse suffix))

--| `text` ends with `suffix` exactly when it is some rest followed by
--| `suffix`: `Text.endsWith text suffix = True ↔ ∃ rest, text = rest ++ suffix`.
theorem Text.endsWithSome ∀ (text suffix: Text):
    Text.endsWith text suffix = True ↔ ∃ (rest: Text) => text = Text.append rest suffix :=
  {
    forward = starts =>
      match Text.endsWithCharsRest (Text.toList suffix) (Text.toList text) starts with
        | Witness front same =>
          Witness (Text.fromList front) (Text.ext text (Text.append (Text.fromList front) suffix) same),
    backward = match
      | Witness rest same =>
        rewrite same, List.reverseAppend (Text.toList rest) (Text.toList suffix) then
          Text.startsWithCharsAppend (List.reverse (Text.toList rest)) (List.reverse (Text.toList suffix))
  }

--| Whatever the characters are, they start with no characters.
theorem Text.startsWithCharsEmpty ∀ (chars: List Char): Text.startsWithChars [] chars = True := byComputing

--| Characters that start with `needle` still do once more characters follow them.
--| Induction on `needle`: each step takes the same first character off both lists.
theorem Text.startsWithCharsAppendRight ∀ (needle xs ys: List Char)
    (h: Text.startsWithChars needle xs = True):
    Text.startsWithChars needle (List.append xs ys) = True :=
  match needle, xs with
    | [], xs => byComputing
    | [p, ..ps], [c, ..cs] =>
      match same: Text.sameChar p c with
        | True =>
          Eq.trans
            (Eq.cong (b => if b then Text.startsWithChars ps (List.append cs ys) else False) same)
            (Text.startsWithCharsAppendRight ps cs ys
              (Eq.trans (Eq.cong (b => if b then Text.startsWithChars ps cs else False) same).flipped h))

--| Characters that start with `needle` contain it.
theorem Text.containsCharsOfStarts ∀ (needle chars: List Char)
    (h: Text.startsWithChars needle chars = True):
    Text.containsChars needle chars = True :=
  match chars with
    | [] => h
    | [c, ..cs] => Eq.trans (Eq.cong (b => if b then True else Text.containsChars needle cs) h) byComputing

--| Every list of characters contains the empty `needle`.
theorem Text.containsCharsEmpty ∀ (chars: List Char): Text.containsChars [] chars = True :=
  Text.containsCharsOfStarts [] chars (Text.startsWithCharsEmpty chars)

--| Characters contain themselves.
theorem Text.containsCharsSelf ∀ (chars: List Char): Text.containsChars chars chars = True :=
  Text.containsCharsOfStarts chars chars
    (Eq.trans
      (Eq.cong (Text.startsWithChars chars) (List.appendNil chars)).flipped
      (Text.startsWithCharsAppend [] chars))

--| Characters hold a needle of one character exactly when that character is among them: what
--| [`Text.splitOnAbsent`] says for a separator of one character.
theorem Text.containsCharsSingle ∀ (char: Char) (chars: List Char): Text.containsChars [char] chars ↔ char ∈ chars :=
  match chars with
    | [] => { forward = found => cases, backward = .impossible }
    | [head, ..rest] =>
      let later := Text.containsCharsSingle char rest
      match hit: Text.sameChar char head with
        | True => { forward = _ => Inl (Text.sameCharSound char head hit).flipped, backward = _ => byComputing }
        | False => {
          forward = found => Inr (later.forward found),
          backward = match
            | Inl same =>
              let clash := rewrite same, Text.sameCharRefl char at hit then hit
              cases
            | Inr among => later.backward among
        }

--| What the tail of the characters contains, the characters contain.
theorem Text.containsCharsCons ∀ (needle: List Char) (c: Char) (cs: List Char)
    (h: Text.containsChars needle cs = True):
    Text.containsChars needle [c, ..cs] = True :=
  match same: Text.startsWithChars needle [c, ..cs] with
    | True => Text.containsCharsOfStarts needle [c, ..cs] same
    | False => Eq.trans (Eq.cong (b => if b then True else Text.containsChars needle cs) same) h

--| Characters put after characters that contain `needle` still contain it.
--| Induction on the front part: its first character either starts an occurrence
--| (which stays one with more characters after it) or is skipped.
theorem Text.containsCharsAppendLeft ∀ (needle xs ys: List Char)
    (h: Text.containsChars needle xs = True):
    Text.containsChars needle (List.append xs ys) = True :=
  match xs with
    | [] =>
      match needle with
        | [] => Text.containsCharsEmpty ys
    | [c, ..cs] =>
      match same: Text.startsWithChars needle [c, ..cs] with
        | True =>
          Text.containsCharsOfStarts needle
            (List.append [c, ..cs] ys)
            (Text.startsWithCharsAppendRight needle [c, ..cs] ys same)
        | False =>
          Text.containsCharsCons needle c
            (List.append cs ys)
            (Text.containsCharsAppendLeft needle cs ys
              (Eq.trans (Eq.cong (b => if b then True else Text.containsChars needle cs) same).flipped h))

--| Characters put before characters that contain `needle` still contain it.
theorem Text.containsCharsAppendRight ∀ (needle xs ys: List Char)
    (h: Text.containsChars needle ys = True):
    Text.containsChars needle (List.append xs ys) = True :=
  match xs with
    | [] => h
    | [c, ..cs] => Text.containsCharsCons needle c (List.append cs ys) (Text.containsCharsAppendRight needle cs ys h)

--| Every text contains itself.
theorem Text.containsSelf ∀ (text: Text): Text.contains text text = True := Text.containsCharsSelf (Text.toList text)

--| Every text contains the empty text.
theorem Text.containsEmpty ∀ (text: Text): Text.contains text "" = True := Text.containsCharsEmpty (Text.toList text)

--| What `front` contains, `front` followed by `back` contains.
theorem Text.containsAppendLeft ∀ (front back needle: Text)
    (h: Text.contains front needle = True):
    Text.contains (Text.append front back) needle = True :=
  Text.containsCharsAppendLeft (Text.toList needle) (Text.toList front) (Text.toList back) h

--| What `back` contains, `front` followed by `back` contains.
theorem Text.containsAppendRight ∀ (front back needle: Text)
    (h: Text.contains back needle = True):
    Text.contains (Text.append front back) needle = True :=
  Text.containsCharsAppendRight (Text.toList needle) (Text.toList front) (Text.toList back) h

--| A text with `needle` in the middle contains it.
theorem Text.containsAppendMiddle ∀ (front needle back: Text):
    Text.contains (Text.append front (Text.append needle back)) needle = True :=
  Text.containsAppendRight front
    (Text.append needle back)
    needle
    (Text.containsAppendLeft needle back needle (Text.containsSelf needle))

--| The characters `Text.joinWith` makes from `field` and the `texts` after it,
--| with `separator` between each two, contain `needle` when `field` does or
--| `part`, one of the texts, does.
theorem Text.containsJoinTextChars ∀ (needle separator field: List Char) (texts: List Text) (part: Text)
    (inPart: Text.containsChars needle (Text.toList part) = True)
    (found: (Text.containsChars needle field = True) ∨ (part ∈ texts)):
    Text.containsChars needle (Text.joinTextChars separator field (Text.charListsOf texts)) = True :=
  match texts, found with
    | [], Inl h => h
    | [], Inr m => m.impossible
    | [next, ..later], Inl h => Text.containsCharsAppendLeft needle field _ h
    | [next, ..later], Inr (Inl same) =>
      Text.containsCharsAppendRight needle field _
        (Text.containsCharsAppendRight needle separator _
          (Text.containsJoinTextChars needle separator
            (Text.toList next)
            later
            part
            inPart
            (Inl (rewrite same then inPart))))
    | [next, ..later], Inr (Inr m) =>
      Text.containsCharsAppendRight needle field _
        (Text.containsCharsAppendRight needle separator _
          (Text.containsJoinTextChars needle separator (Text.toList next) later part inPart (Inr m)))

--| A text joined from parts contains whatever one of the parts contains,
--| whatever the separator: `Text.joinWith ["ab", "cd"] ", "` contains `"d"`.
theorem Text.containsJoinWithPart ∀ (texts: List Text) (separator part needle: Text)
    (h: part ∈ texts)
    (inPart: Text.contains part needle = True):
    Text.contains (Text.joinWith texts separator) needle = True :=
  match texts, h with
    | [], h => h.impossible
    | [first, ..rest], Inl same =>
      Text.containsJoinTextChars
        (Text.toList needle)
        (Text.toList separator)
        (Text.toList first)
        rest
        part
        inPart
        (Inl (rewrite same then inPart))
    | [first, ..rest], Inr m =>
      Text.containsJoinTextChars
        (Text.toList needle)
        (Text.toList separator)
        (Text.toList first)
        rest
        part
        inPart
        (Inr m)

--| A text joined from parts contains each part, whatever the separator:
--| `Text.joinWith ["a", "b"] ", "` contains `"a"` and `"b"`.
theorem Text.containsJoinWith ∀ (texts: List Text) (separator part: Text)
    (h: part ∈ texts):
    Text.contains (Text.joinWith texts separator) part = True :=
  Text.containsJoinWithPart texts separator part part h (Text.containsSelf part)

--| A text padded on the right contains whatever the text contains.
theorem Text.padRightContains ∀ (text: Text) (width: Nat) (char: Char) (needle: Text)
    (h: Text.contains text needle = True):
    Text.contains (Text.padRight text width char) needle = True :=
  Text.containsCharsAppendLeft
    (Text.toList needle)
    (Text.toList text)
    (List.replicate (width - List.length (Text.toList text)) char)
    h

test "contains of a join" :=
  Text.contains (Text.joinWith ["ab", "cd", "e"] ", ") "cd"
    ∧ Text.contains (Text.append "x" (Text.append "yz" "w")) "yz"
    ∧ Text.contains (Text.joinWith ["ab", "cd"] ", ") "d"

theorem Text.takeDropChars ∀ (n: Nat) (cs: List Char): List.append (List.take cs n) (List.drop cs n) = cs :=
  match n, cs with
    | Zero, cs => byComputing
    | Succ n, [] => byComputing
    | Succ n, [c, ..cs] => Eq.cong (Cons c) (Text.takeDropChars n cs)

theorem Text.takeAppendDrop ∀ (t: Text) (n: Nat): Text.append (Text.take t n) (Text.drop t n) = t :=
  Text.ext (Text.append (Text.take t n) (Text.drop t n)) t (Text.takeDropChars n (Text.toList t))

test "take and drop" := Text.take "héllo" 2 == "hé" ∧ Text.drop "héllo" 2 == "llo"
test "take and drop past the end" := Text.take "ab" 9 == "ab" ∧ Text.drop "ab" 9 == ""
test "stripPrefix" := Text.stripPrefix "L68" "L" == Some "68" ∧ Text.stripPrefix "R68" "L" == None
test "stripSuffix" := Text.stripSuffix "L68" "68" == Some "L" ∧ Text.stripSuffix "L68" "x" == None
test "startsWith and endsWith" :=
  Text.startsWith "abc" "ab" ∧ Text.endsWith "abc" "bc" ∧ ¬(Text.startsWith "abc" "abcd")
test "startsWith and endsWith at the ends" :=
  Text.startsWith "abc" "abc"
    ∧ Text.endsWith "abc" "abc"
    ∧ Text.startsWith "abc" ""
    ∧ Text.endsWith "abc" ""
    ∧ ¬(Text.endsWith "abc" "abcd")
    ∧ ¬(Text.endsWith "abc" "ab")
test "contains" := Text.contains "abcd" "bc" ∧ ¬(Text.contains "abcd" "ca") ∧ Text.contains "" ""

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The text `count` times over: `"ab".repeat 3` is `"ababab"`, and `text.repeat 0` is the empty text.
def Text.repeat (text: Text) (count: Nat): Text := List.replicate count text.toList |> .concat |> Text.fromList

--| The text cut into pieces of `size` characters, the last one shorter if need be:
--| `"abcde".chunksOf 2` is `["ab", "cd", "e"]`. As `List.chunksOf` does for
--| lists, `size = 0` gives the whole text as one chunk (none for an empty text).
def Text.chunksOf (text: Text) (size: Nat): List Text := text.toList.chunksOf size |> .map Text.fromList

test "Text.repeat" := Text.repeat "ab" 3 == "ababab" ∧ Text.repeat "ab" 0 == "" ∧ Text.repeat "" 4 == ""
test "Text.chunksOf" := Text.chunksOf "abcde" 2 == ["ab", "cd", "e"] ∧ Text.chunksOf "" 2 == []
test "Text.chunksOf zero" := Text.chunksOf "abc" 0 == ["abc"]
test "Text.words" :=
  "a  b\tc\n d ".words == ["a", "b", "c", "d"] ∧ "".words == [] ∧ "  ".words == [] ∧ "ab".words == ["ab"]
test "trim removes Unicode White_Space" := Text.trim "\u{A0}\u{3000}x y\u{85}\u{2028}\u{2003}" == "x y"
test "trim keeps the byte order mark" := Text.length (Text.trim "\u{FEFF}x\u{FEFF}") == 3
test "words splits on Unicode White_Space" := "a\u{A0}b\u{3000}c".words == ["a", "b", "c"]
test "isAsciiSpace is ASCII only" :=
  Char.isAsciiSpace ' ' ∧ ¬(Char.isAsciiSpace '\u{A0}') ∧ Char.isWhitespace '\u{A0}' ∧ ¬(Char.isWhitespace '\u{FEFF}')

--| Whether a character is an ASCII letter, `a` to `z` or `A` to `Z`.
def Char.isAsciiLetter (char: Char): Bool :=
  let code := char.toNat
  (97 <= code <= 122) || (65 <= code <= 90)

--| Whether a character is an ASCII letter or digit.
def Char.isAsciiAlphanumeric (char: Char): Bool := char.isAsciiLetter || char.isAsciiDigit

test "Char.isAsciiLetter" :=
  Char.isAsciiLetter 'a'
    ∧ Char.isAsciiLetter 'Z'
    ∧ ¬(Char.isAsciiLetter '0')
    ∧ ¬(Char.isAsciiLetter '.')
    ∧ ¬(Char.isAsciiLetter 'é')
test "Char.isAsciiDigit" :=
  Char.isAsciiDigit '0'
    ∧ Char.isAsciiDigit '7'
    ∧ Char.isAsciiDigit '9'
    ∧ ¬(Char.isAsciiDigit '/')
    ∧ ¬(Char.isAsciiDigit ':')
    ∧ ¬(Char.isAsciiDigit 'a')
    ∧ ¬(Char.isAsciiDigit '٣')
test "Char.isAsciiAlphanumeric" :=
  Char.isAsciiAlphanumeric 'q' ∧ Char.isAsciiAlphanumeric '7' ∧ ¬(Char.isAsciiAlphanumeric '#')

--| The number of bytes the text takes as UTF-8: one for each character
--| below U+0080, up to four for the rest ([`Char.utf8`]). `"é→"` is 5
--| bytes, where its [`Text.length`] is 2. A file's size is this.
def Text.utf8Length (text: Text): Nat := text.toList.sumBy (c => (Char.utf8 c).length)

test "utf8Length counts bytes" := "aé→😀".utf8Length == 10 ∧ "".utf8Length == 0

test "splitOnce" :=
  "line 3, column 9: x".splitOnce ", column " == Some ("line 3", "9: x")
    ∧ "a-b-c".splitOnce "-" == Some ("a", "b-c")
    ∧ "-b".splitOnce "-" == Some ("", "b")
    ∧ "a-".splitOnce "-" == Some ("a", "")
    ∧ "ab".splitOnce "-" == None
    ∧ "".splitOnce "-" == None
    ∧ "ab".splitOnce "" == None
    ∧ "aab".splitOnce "ab" == Some ("a", "")
    ∧ "aaa".splitOnce "aa" == Some ("", "a")

--| Equal `Text`s compare `==`.
theorem Text.beqOfEq ∀ (text expected: Text) (same: text = expected): (text == expected) = True :=
  rewrite same then DecEq.refl expected

--| Characters that compare `==` as `False` differ.
theorem Char.neOfBeqFalse ∀ (first other: Char) (differs: (first == other) = False): first ≠ other := same =>
  DecEq.soundFalse first other differs same

--| A text that equals one of two texts by `==` is one of the two.
theorem Text.eqOfOrBeq ∀ [text first second: Text]
    (either: (text == first || text == second) = True):
    text = first ∨ text = second :=
  match (Bool.orReads (text == first) (text == second)).forward either with
    | Inl one => Inl (DecEq.sound one)
    | Inr other => Inr (DecEq.sound other)

--| Characters left after dropping the leading spaces do not start with a space.
theorem Text.startsWithSpaceDropWhile ∀ (chars: List Char):
    Text.startsWithChars [' '] (chars.dropWhile (char => char == ' ')) = False :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      match space: char == ' ' with
        | True => Text.startsWithSpaceDropWhile rest
        | False =>
          let other: Text.sameChar ' ' char = False := calc Text.sameChar ' ' char
            _ = Nat.equal (Char.toNat char) (Char.toNat ' ') := Nat.equalComm (Char.toNat ' ') (Char.toNat char)
            _ = False := space
          rewrite other

--| A text that is not empty has a non-zero length.
theorem Text.lengthNeZeroOfNotEmpty ∀ (text: Text) (filled: text.isEmpty = False): text.length ≠ 0 :=
  match text, filled with
    | MkText [], never => cases
    | MkText [first, ..rest], _ => same => cases

--| A character's code is at most U+10FFFF.
theorem Char.toNatLe ∀ (char: Char): char.toNat ≤ 1114111 := match char with | MkChar code valid => cases

--| [`Char.fromNat`]'s shape with the test a variable, so that it can be
--| split on.
def Char.fromTest (answer: Bool) (make: answer = True → Char): Option Char :=
  if holds: answer = True then Some (make holds) else None

--| [`Char.fromTest`] on a test that holds makes the character.
theorem Char.fromTestTrue ∀ (answer: Bool) (make: answer = True → Char)
    (holds: answer = True):
    Char.fromTest answer make = Some (make holds) :=
  match answer, make, holds with
    | True, make, holds => byComputing
    | False, make, holds => cases

--| The character with a character's code is that character.
theorem Char.fromNatToNat ∀ (char: Char): Char.fromNat char.toNat = Some char := match char with
  | MkChar code valid => Char.fromTestTrue (Char.isScalar code) (holds => MkChar code holds) valid

--| The character that [`Char.fromNat`] gives for a number has that number. The
--| converse of [`Char.fromNatToNat`].
theorem Char.toNatOfFromNat ∀ (code: Nat) (char: Char) (is: Char.fromNat code = Some char): char.toNat = code :=
  if scalar: Char.isScalar code = True then
    (Eq.cong Char.toNat (Option.someInjective (rewrite Char.fromNat.eq.ifTrue code scalar at is then is))).flipped
  else Void.impossible (Option.noneNotSome char (rewrite Char.fromNat.eq.ifFalse code scalar at is then is))

--| An ASCII character is one byte.
theorem Char.utf8LengthAscii ∀ (char: Char) (ascii: char.toNat < 128): (Char.utf8 char).length = 1 :=
  let leq: char.toNat ≤ 127 := arithmetic
  rewrite leq

--| A character has some bytes.
theorem Char.utf8LengthNeZero ∀ (char: Char): ((Char.utf8 char).length == 0) = False :=
  match Nat.leq char.toNat 127 with
    | True => byComputing
    | False =>
      match Nat.leq char.toNat 2047 with
        | True => byComputing
        | False =>
          match Nat.leq char.toNat 65535 with
            | True | False => byComputing

--| Characters none of which is a line break do not contain one.
theorem Text.containsLineBreakFalse ∀ (chars: List Char)
    (none: chars.all (char => char != '\n') = True):
    Text.containsChars ['\n'] chars = False :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let notBreak: ((char != '\n'): Bool) = True := Bool.andLeft none
      let differ: Text.sameChar '\n' char = False := arithmetic
      rewrite differ, Text.containsLineBreakFalse rest (Bool.andRight none)

--| Characters that do not contain a line break are none of them one.
theorem Text.allNotLineBreak ∀ (chars: List Char)
    (none: Text.containsChars ['\n'] chars = False):
    chars.all (char => char != '\n') = True :=
  match chars with
    | [] => byComputing
    | [first, ..rest] =>
      match same: Text.sameChar '\n' first with
        | False =>
          Bool.andIntro
            (match isBreak: first == '\n' with
              | True => cases
              | False => byComputing)
            (Text.allNotLineBreak rest none)

--| Characters with no line break after the first have none after it either.
theorem Text.containsLineBreakTail ∀ (char: Char) (rest: List Char)
    (free: Text.containsChars ['\n'] [char, ..rest] = False):
    Text.containsChars ['\n'] rest = False :=
  match later: Text.containsChars ['\n'] rest with
    | True =>
      let found := Text.containsCharsCons ['\n'] char rest later
      (Bool.falseNotTrue (Eq.trans free.flipped found)).impossible
    | False => byComputing

--| An ASCII digit is not a blank.
theorem Char.notWhitespaceOfDigit ∀ (char: Char) (digit: char.isAsciiDigit): ¬char.isWhitespace := blank =>
  let (low, high) := digit.read
  let offset: Nat := char.toNat - 48
  let is: char.toNat = offset + 48 := arithmetic
  let small: offset ≤ 9 := arithmetic
  let none: Char.isWhitespaceCode (offset + 48) = False := match offset with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases
  (rewrite is, none at blank then cases)

--| One step of `Text.wordsChars`, from the front.
theorem Text.wordsCharsCons ∀ (c: Char) (cs: List Char):
    Text.wordsChars [c, ..cs] = Text.wordsStep c (Char.isWhitespace c) (Text.wordsChars cs) :=
  let step: Pair (List Char) (List (List Char)) → Char → Pair (List Char) (List (List Char)) := seen char =>
    Text.wordsStep char (Char.isWhitespace char) seen
  calc Text.wordsChars [c, ..cs]
    _ = (List.reverseOnto cs [] ++ [c]).foldLeft (MkPair [] []) step := rewrite <- List.reverseOntoAppend cs [c]
    _ = [c].foldLeft ((List.reverseOnto cs []).foldLeft (MkPair [] []) step) step :=
      List.foldLeftAppend (List.reverseOnto cs []) (MkPair [] []) [c] step

--| Characters without a blank join the first word of what follows them.
theorem Text.wordsCharsRun ∀ (word rest: List Char)
    (solid: ∀ (c ∈ word) => ¬c.isWhitespace):
    Text.wordsChars (word ++ rest) = MkPair (word ++ (Text.wordsChars rest).fst) (Text.wordsChars rest).snd :=
  match word with
    | [] => (match Text.wordsChars rest with | MkPair _ _ => byComputing)
    | [c, ..more] =>
      let here: Char.isWhitespace c = False := Bool.falseOfNotTrue _ (solid c (Inl byComputing))
      rewrite Text.wordsCharsCons c (more ++ rest),
          here,
          Text.wordsCharsRun more rest (d member => solid d (Inr member))

--| [`Text.wordsJoin`] for a list that has a first word.
--|
--| The first word runs up to the blank ([`Text.wordsCharsRun`]), the blank
--| closes what follows it, and the rest is by recursion.
theorem Text.wordsJoinCons ∀ (word: Text) (words: List Text)
    (each: ∀ (w ∈ [word, ..words]) => w.toList ≠ [] ∧ (∀ (c ∈ w.toList) => ¬c.isWhitespace)):
    (Text.join [word, ..words] ' ').words = [word, ..words] :=
  match word with
    | MkText chars =>
      let (filled, solid) := each (MkText chars) (Inl byComputing)
      match chars with
        | [] => (filled byComputing).impossible
        | [first, ..others] =>
          match words with
            | [] =>
              let alone := Text.wordsCharsRun [first, ..others] [] solid
              rewrite List.appendNil [first, ..others] at alone then rewrite alone
            | [next, ..later] =>
              let rest := Text.joinChars ' ' next.toList (Text.charListsOf later)
              let ih := Text.wordsJoinCons next later (w member => each w (Inr member))
              let blank: Char.isWhitespace ' ' = True := byComputing
              let run: Text.wordsChars ([first, ..others] ++ [' ', ..rest])
                = MkPair
                  ([first, ..others] ++ [])
                  (Text.wordsClose (Text.wordsChars rest).fst (Text.wordsChars rest).snd) :=
                rewrite Text.wordsCharsRun [first, ..others] [' ', ..rest] solid,
                    Text.wordsCharsCons ' ' rest,
                    blank then
                  (match Text.wordsChars rest with | MkPair _ _ => byComputing)
              let after: Text.textsOf (Text.wordsClose (Text.wordsChars rest).fst (Text.wordsChars rest).snd)
                = [next, ..later] :=
                (match split: Text.wordsChars rest with
                  | MkPair front done =>
                    let same: (MkText rest).words = Text.textsOf (Text.wordsClose front done) := rewrite split
                    Eq.trans same.flipped ih)
              calc (MkText ([first, ..others] ++ [' ', ..rest])).words
                _ = Text.wordsFinish (Text.wordsChars ([first, ..others] ++ [' ', ..rest])) := byComputing
                _ = Text.wordsFinish
                    (MkPair
                      ([first, ..others] ++ [])
                      (Text.wordsClose (Text.wordsChars rest).fst (Text.wordsChars rest).snd)) := rewrite run
                _ = [
                    MkText [first, ..others],
                    ..Text.textsOf (Text.wordsClose (Text.wordsChars rest).fst (Text.wordsChars rest).snd)
                  ] := rewrite List.appendNil others
                _ = [MkText [first, ..others], next, ..later] := rewrite after

--| The words of texts without blanks, joined by one blank, are those texts: a
--| line printed this way is read back by `.words`. `Nat.toTextNoWhitespace` and
--| `Date.textNoWhitespace` give the premise for numbers and dates.
theorem Text.wordsJoin ∀ (words: List Text)
    (each: ∀ (w ∈ words) => w.toList ≠ [] ∧ (∀ (c ∈ w.toList) => ¬c.isWhitespace)):
    (Text.join words ' ').words = words :=
  match words with
    | [] => byComputing
    | [word, ..more] => Text.wordsJoinCons word more each
