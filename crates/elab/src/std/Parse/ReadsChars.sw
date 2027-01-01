import Parse.Problem (Expected, Literal, Message)
import Effect.AlwaysTreeOf (AlwaysCall)

-- `Parse.Reads` lemmas for the character pieces of Parse/Chars.sw and the
-- text runners; the generic ones are in Parse/Reads.sw.

theorem Parse.readsChar ∀ [inv: Parse.Invariant Char] (expected: Char):
    Parse.ReadsIn inv (() => Parse.char expected) (read u => read = [expected]) :=
  Parse.readsWeaken
    (Parse.readsMap (() => Parse.satisfy "'${expected}'" (== expected)) (char => ()) _ Parse.readsSatisfy)
    (read u h => match h with | Witness char (Both (Both one same) unit) => rewrite one, same.read)

theorem Parse.readsText ∀ [inv: Parse.Invariant Char] (expected: Text):
    Parse.ReadsIn inv (() => Parse.text expected) (read u => read = expected.toList) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.literal { items = expected.toList, same = Text.sameChar })
      (found =>
        if found then ()
        else
          Parse.note (Literal expected)
          Empty.absurd Parse.stop()) _
      (found read u => found = True ∧ read = [])
      (Parse.readsLiteral { items = expected.toList, same = Text.sameChar } Text.sameCharSound)
      (match
        | True => Parse.readsWeaken (Parse.readsPure ()) (read u both => Both byComputing both.left)
        | False => from fine total state value after here honest h => (Result.errNotOk h).impossible))
    (read u h =>
      match h with
        | Witness firstRead (Witness nextRead (Witness found (Both split (Both literal (Both isTrue none))))) =>
          rewrite split, none, List.appendNil firstRead, literal, isTrue)

theorem Parse.readsTakeWhile ∀ [inv: Parse.Invariant Char] (passes: Char → Bool):
    Parse.ReadsIn inv (() => Parse.takeWhile passes) (read taken =>
      taken = Text.fromList read ∧ read.all passes = True) :=
  Parse.readsWeaken (Parse.readsMap (() => Parse.span passes) Text.fromList _ (Parse.readsSpan passes)) (read taken h =>
    match h with
      | Witness chars (Both (Both same all) made) =>
        rewrite made, <- same then Both byComputing (rewrite same then all))

theorem Parse.readsTakeWhile1 [inv: Parse.Invariant Char] [what: Text] [passes: Char → Bool]:
    Parse.ReadsIn inv (() => Parse.takeWhile1 what passes) (read taken =>
      read ≠ [] ∧ read.all passes = True ∧ taken = Text.fromList read) :=
  Parse.readsSpanNonEmpty passes what Text.fromList

--| The value of decimal digits.
def Parse.digitsValue (digits: List Char): Nat := digits.map (.digitValue.getOrElse 0) |> Nat.fromDigits

--| [`Parse.readsNat`] from a state whose input is `digits`, all digits,
--| then `rest`, which doesn't start with one. With no digits `nat` fails
--| ([`Parse.runFromNatAbsent`]), so it can't have given `value`; otherwise
--| it reads them all ([`Parse.runFromNatThere`]), which fixes `value` and
--| `after`, and `after` is honest by the lengths of `digits` and `rest`.
theorem Parse.readsNatSplit ∀ (total: Nat) (state: Parse.State Char) (value: Nat)
    (after: Parse.Mark Char) (digits rest: List Char)
    (starts: state.at.rest = digits ++ rest)
    (all: digits.all Parse.isDigit = True)
    (stops: rest.takeWhile Parse.isDigit = [])
    (honest: Parse.Honest total state.at)
    (h: Parse.runFrom state (() => (Parse.nat(), Parse.mark())) = Ok (value, after)):
    ∃ (read: List Char) => state.at.rest = read ++ after.rest
      ∧ Parse.Honest total after
      ∧ (read ≠ [] ∧ read.all Parse.isDigit = True ∧ value = Parse.digitsValue read) :=
  match digits with
    | [] =>
      let absent: List.takeWhile state.at.rest Parse.isDigit = [] := rewrite starts then stops
      (Result.errNotOk (rewrite Parse.runFromNatAbsent state _ absent at h)).impossible
    | [first, ..others] =>
      let some := List.consNotNil first others
      let ran := rewrite Parse.runFromNatThere state [first, ..others] rest _ starts some all stops at h
      let same := Result.okInjective ran
      let valueSame: Parse.digitsValue [first, ..others] = value := Pair.mkInjectiveFst same
      let atSame: (state.advance rest [first, ..others].length).at = after := Pair.mkInjectiveSnd same
      let lengths: state.at.rest.length = [first, ..others].length + rest.length :=
        rewrite starts then List.lengthAppend [first, ..others] rest
      Witness
        [first, ..others]
        (rewrite <- atSame then
          Both starts (Both (Both arithmetic arithmetic) (Both some (Both all valueSame.flipped))))

--| `nat` reads one or more digits, and gives their value.
theorem Parse.readsNat [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.nat (read n => read ≠ [] ∧ read.all Parse.isDigit = True ∧ n = Parse.digitsValue read) :=
  Parse.readsInOfRuns (total state value after fine honest h =>
    Parse.readsNatSplit total state value after
      (state.at.rest.takeWhile Parse.isDigit)
      (state.at.rest.dropWhile Parse.isDigit)
      (List.takeWhileDropWhile Parse.isDigit state.at.rest).flipped
      (List.allTakeWhile Parse.isDigit state.at.rest)
      (List.takeWhileAppendStops Parse.isDigit
        (state.at.rest.takeWhile Parse.isDigit)
        (state.at.rest.dropWhile Parse.isDigit)
        (rewrite List.takeWhileDropWhile Parse.isDigit state.at.rest))
      honest
      h)

--| What `Text.toNat` reads: a text of one or more ASCII digits is
--| `Some (Parse.digitsValue chars)`, and any other text is `None`. The
--| digits are those `Parse.nat` reads ([`Parse.readsNat`]).
--| For example `Text.toNat (Text.fromList chars)` is `Some` exactly when
--| `chars ≠ [] ∧ chars.all Parse.isDigit`.
--| It is declared here, not under `Text/`, because it needs `Parse.digitsValue`
--| and a program's `import Std (Text)` loads every `Text/` file: a file there
--| using the parser's lemmas made such imports about 15% dearer (SW-2004).
theorem Text.toNatDigits ∀ (chars: List Char):
    Text.toNat (Text.fromList chars)
      = (if chars ≠ [] ∧ chars.all Parse.isDigit then Some (Parse.digitsValue chars) else None) :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      rewrite List.allCong [char, ..rest] Parse.isDigit (.digitValue.isSome) Char.isAsciiDigitDigitValue then
        Text.readDigitsValue 0 [char, ..rest]

--| A text that `toNat` reads is digits, at least one.
theorem Text.toNatSomeDigits ∀ (text: Text) (number: Nat)
    (reads: text.toNat = Some number):
    text.toList ≠ [] ∧ text.toList.all Parse.isDigit :=
  let known: (Text.fromList text.toList).toNat = Some number := reads
  rewrite Text.toNatDigits at known then
    match digits: (text.toList ≠ [] ∧ text.toList.all Parse.isDigit: Bool) with
      | True => Both digits.read.left.read.read digits.read.right

--| A text that `toNat` reads has its number as the value of its digits.
theorem Text.toNatSomeValue ∀ (text: Text) (number: Nat)
    (reads: text.toNat = Some number):
    Parse.digitsValue text.toList = number :=
  let known: (Text.fromList text.toList).toNat = Some number := reads
  rewrite Text.toNatDigits at known then
    match digits: (text.toList ≠ [] ∧ text.toList.all Parse.isDigit: Bool) with | True => Option.someInjective known

--| Leading zeros don't change the value of digits: "007" is 7.
theorem Parse.digitsValueZeros ∀ (count: Nat) (digits: List Char):
    Parse.digitsValue (List.replicate count '0' ++ digits) = Parse.digitsValue digits :=
  match count with
    | Zero => byComputing
    | Succ more => Parse.digitsValueZeros more digits

--| A number written out, with zeros in front up to `width` characters, reads back:
--| `(7.toText.padLeft 3 '0').toNat` is `Some 7`. A number already that long gets no zeros.
--|
--| The padded text is zeros then the number's own digits: all digits, at least one, and of the
--| same value.
theorem Text.toNatPadLeftZero ∀ (number width: Nat): (number.toText.padLeft width '0').toNat = Some number :=
  let read := Text.toNatToText number
  let (some, all) := Text.toNatSomeDigits number.toText number read
  let zeros := List.replicate (width - number.toText.toList.length) '0'
  let chars := zeros ++ number.toText.toList
  let nonEmpty: chars ≠ [] := List.appendNotNilRight zeros number.toText.toList some
  let digits: chars.all Parse.isDigit :=
    List.allAppendTrue zeros number.toText.toList Parse.isDigit (List.allReplicate _ '0' Parse.isDigit byComputing) all
  let value: Parse.digitsValue chars = number :=
    Eq.trans (Parse.digitsValueZeros _ number.toText.toList) (Text.toNatSomeValue number.toText number read)
  let readable: (chars ≠ [] ∧ chars.all Parse.isDigit: Bool) = True := (DecEq.trueOfNe nonEmpty, digits)
  let padded: (Text.fromList chars).toNat = Some number := rewrite Text.toNatDigits chars, readable, value
  padded

--| `digit` reads one digit and gives its value.
theorem Parse.readsDigit [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.digit (read d => ∃ (char: Char) => read = [char] ∧ char.toDigit = Some d) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.satisfy "a digit" Parse.isDigit)
      (char => Parse.need char.toDigit "expected a digit") _
      (char read d => read = [] ∧ char.toDigit = Some d)
      Parse.readsSatisfy
      (char => Parse.readsNeed char.toDigit _))
    (read d h =>
      match h with
        | Witness firstRead (Witness nextRead (Witness char (Both split (Both (Both one digit) (Both none made))))) =>
          Witness char (Both (rewrite split, none, List.appendNil firstRead, one) made))

theorem Parse.readsSpaces [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.spaces (read u => read.all Parse.isSpace = True) :=
  Parse.readsWeaken
    (Parse.readsMap (() => Parse.span Parse.isSpace) (skipped => ()) _ (Parse.readsSpan Parse.isSpace))
    (read u h => match h with | Witness skipped (Both (Both same all) unit) => rewrite same then all)

theorem Parse.readsSpaces1 [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.spaces1 (read u => read ≠ [] ∧ read.all Parse.isSpace = True) :=
  Parse.readsWeaken
    (Parse.readsMap (() => Parse.takeWhile1 "a space" Parse.isSpace) (skipped => ()) _ Parse.readsTakeWhile1)
    (read u h => match h with | Witness skipped (Both (Both some (Both all made)) unit) => Both some all)

--| What `token` reads: spaces, what `p` read, spaces.
def Parse.Padded (spec: List Char → a → Prop) (read: List Char) (value: a): Prop :=
  ∃ (before: List Char) => ∃ (middle: List Char) => ∃ (after: List Char) => read = before ++ (middle ++ after)
    ∧ before.all Parse.isSpace = True
    ∧ spec middle value
    ∧ after.all Parse.isSpace = True

theorem Parse.readsToken ∀ [inv: Parse.Invariant Char] (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.token p) (Parse.Padded spec) :=
  Parse.readsWeaken
    (Parse.readsBind _ _ _
      (u => Parse.Then spec (v read w => read.all Parse.isSpace = True ∧ w = v))
      Parse.readsSpaces
      (u =>
        Parse.readsBind p
          (v =>
            Parse.spaces()
            v)
          spec
          (v read w => read.all Parse.isSpace = True ∧ w = v)
          reads
          (v =>
            Parse.readsWeaken (Parse.readsMap Parse.spaces (u => v) _ Parse.readsSpaces) (read w h =>
              match h with | Witness _ (Both all same) => Both all same))))
    (read value h =>
      match h with
        | Witness before (Witness rest (Witness u (Both split (Both spaced inner)))) =>
          match inner with
            | Witness middle (Witness after (Witness v (Both split2 (Both holds (Both spacedAfter same))))) =>
              Witness before
                (Witness middle
                  (Witness after
                    (Both (rewrite split, split2) (Both spaced (Both (rewrite same then holds) spacedAfter))))))

--| A line break: "\n" or "\r\n".
def Parse.LineBreak (read: List Char): Prop := read = ['\n'] ∨ read = ['\r', '\n']

--| "\n", else "\r\n", else fail: `newline`, and `lineEnd` away from the end.
theorem Parse.readsLineBreak ∀ [inv: Parse.Invariant Char] (what: Text):
    Parse.ReadsIn inv
      (() =>
        if Parse.literal { items = ['\n'], same = Text.sameChar } then ()
        else if Parse.literal { items = ['\r', '\n'], same = Text.sameChar } then ()
        else Parse.expected what)
      (read u => Parse.LineBreak read) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.literal { items = ['\n'], same = Text.sameChar })
      (found =>
        if found then ()
        else if Parse.literal { items = ['\r', '\n'], same = Text.sameChar } then ()
        else Parse.expected what) _
      (found read u => (found = True ∧ read = []) ∨ (found = False ∧ Parse.LineBreak read))
      (Parse.readsLiteral { items = ['\n'], same = Text.sameChar } Text.sameCharSound)
      (match
        | True => Parse.readsWeaken (Parse.readsPure ()) (read u both => Inl (Both byComputing both.left))
        | False =>
          Parse.readsWeaken
            (Parse.readsBind
              (() => Parse.literal { items = ['\r', '\n'], same = Text.sameChar })
              (found => if found then () else Parse.expected what) _
              (found read u => found = True ∧ read = [])
              (Parse.readsLiteral { items = ['\r', '\n'], same = Text.sameChar } Text.sameCharSound)
              (match
                | True => Parse.readsWeaken (Parse.readsPure ()) (read u both => Both byComputing both.left)
                | False => Parse.readsExpected what))
            (read u h =>
              match h with
                | Witness firstRead (Witness nextRead (Witness found (Both split (Both literal (Both isTrue none))))) =>
                  Inr (Both byComputing (Inr (rewrite split, none, List.appendNil firstRead, literal, isTrue))))))
    (read u h =>
      match h with
        | Witness firstRead (Witness nextRead (Witness found (Both split (Both literal (Inl (Both isTrue none)))))) =>
          Inl (rewrite split, none, List.appendNil firstRead, literal, isTrue)
        | Witness firstRead
            (Witness nextRead (Witness found (Both split (Both literal (Inr (Both isFalse breaks)))))) =>
          rewrite split, literal, isFalse then breaks)

theorem Parse.readsNewline [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.newline (read u => Parse.LineBreak read) :=
  Parse.readsLineBreak "a line break"

--| `lineEnd` reads a line break, or nothing (at the end).
theorem Parse.readsLineEnd [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.lineEnd (read u => read = [] ∨ Parse.LineBreak read) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.mark())
      (at =>
        if at.left == 0 then ()
        else if Parse.literal { items = ['\n'], same = Text.sameChar } then ()
        else if Parse.literal { items = ['\r', '\n'], same = Text.sameChar } then ()
        else Parse.expected "the end of the line") _
      (at read u => read = [] ∨ Parse.LineBreak read)
      Parse.readsMark
      (at =>
        Parse.readsIf _
          (() => ()) _ _
          (Parse.readsWeaken (Parse.readsPure ()) (read u both => Inl both.left))
          (Parse.readsWeaken (Parse.readsLineBreak "the end of the line") (read u breaks => Inr breaks))))
    (read u h => match Parse.thenNothing _ read u h with | Witness at holds => holds)

theorem Parse.readsBefore ∀ [inv: Parse.Invariant Char] (value: a) (suffix: Text):
    Parse.ReadsIn inv (() => Parse.before value suffix) (read v => read = suffix.toList ∧ v = value) :=
  Parse.readsWeaken (Parse.readsMap (() => Parse.text suffix) (u => value) _ (Parse.readsText suffix)) (read v h =>
    match h with | Witness u (Both same made) => Both same made)

--| What `between opening closing p` reads: `opening`, then what `p` read,
--| then `closing`, giving `p`'s value.
def Parse.Enclosed (opening closing: Text) (spec: List Char → a → Prop) (read: List Char) (value: a): Prop :=
  ∃ (middle: List Char) => read = opening.toList ++ (middle ++ closing.toList) ∧ spec middle value

--| `between opening closing p` reads what [`Parse.Enclosed`] says, where `p`
--| reads `spec`.
theorem Parse.readsBetween ∀ [inv: Parse.Invariant Char] (opening closing: Text)
    (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.between opening closing p) (Parse.Enclosed opening closing spec) :=
  Parse.readsThen (Parse.readsText opening) (openRead u opened =>
    Parse.readsThen reads (middle value holds =>
      Parse.readsThen (Parse.readsText closing) (closeRead u2 closed =>
        Parse.readsDone value (Witness middle (Both (rewrite opened, closed, List.appendNil closing.toList) holds)))))

--| What `pick` tries: the first choice whose word comes next.
def Parse.Picked (choices: List (Text, a)) (read: List Char) (choice: (Text, a)): Prop :=
  choice ∈ choices ∧ read = choice.fst.toList

theorem Parse.readsFindWord ∀ [inv: Parse.Invariant Char] (choices: List (Text, a)):
    Parse.ReadsIn inv
      (() => choices.find (choice => Parse.literal { items = choice.fst.toList, same = Text.sameChar }))
      (Parse.Maybe (Parse.Picked choices)) :=
  match choices with
    | [] => Parse.readsWeaken (Parse.readsPure None) (read found both => rewrite And.right both then And.left both)
    | [choice, ..rest] =>
      Parse.readsWeaken
        (Parse.readsBind
          (() => Parse.literal { items = choice.fst.toList, same = Text.sameChar })
          (found =>
            if found then Some choice
            else rest.find (choice => Parse.literal { items = choice.fst.toList, same = Text.sameChar })) _
          (found read result =>
            (found = True ∧ read = [] ∧ result = Some choice)
              ∨ (found = False ∧ Parse.Maybe (Parse.Picked rest) read result))
          (Parse.readsLiteral { items = choice.fst.toList, same = Text.sameChar } Text.sameCharSound)
          (match
            | True =>
              Parse.readsWeaken (Parse.readsPure (Some choice)) (read result both => Inl (Both byComputing both))
            | False =>
              Parse.readsWeaken (Parse.readsFindWord rest) (read result holds => Inr (Both byComputing holds))))
        (read result h =>
          match h with
            | Witness firstRead
                (Witness nextRead (Witness found (Both split (Both literal (Inl (Both isTrue (Both none same))))))) =>
              rewrite same then Both (Inl byComputing) (rewrite split, none, List.appendNil firstRead, literal, isTrue)
            | Witness firstRead
                (Witness nextRead (Witness found (Both split (Both literal (Inr (Both isFalse later)))))) =>
              Parse.findLater choice rest read result firstRead nextRead (rewrite literal, isFalse) split later)

theorem Parse.findLater ∀ (first: (Text, a)) (rest: List (Text, a)) (read: List Char)
    (result: Option (Text, a)) (firstRead nextRead: List Char)
    (none: firstRead = [])
    (split: read = firstRead ++ nextRead)
    (later: Parse.Maybe (Parse.Picked rest) nextRead result):
    Parse.Maybe (Parse.Picked [first, ..rest]) read result :=
  match result with
    | None => rewrite split, none then later
    | Some choice =>
      match later with
        | Both member same => Both (Inr member) (rewrite split, none then same)

--| `pick` reads one of its words, and gives that word's value.
theorem Parse.readsPick ∀ [inv: Parse.Invariant Char] (choices: NonEmptyList (Text, a)):
    Parse.ReadsIn inv (() => Parse.pick choices) (read value =>
      ∃ (word: Text) => (word, value) ∈ choices.toList ∧ read = word.toList) :=
  Parse.readsWeaken
    [weaker := (read value => ∃ (word: Text) => (word, value) ∈ choices.toList ∧ read = word.toList)]
    (Parse.readsBind
      (() => choices.find (choice => Parse.literal { items = choice.fst.toList, same = Text.sameChar }))
      (match
        | Some (word, value) => value
        | None =>
          Parse.noteWords choices
          Empty.absurd Parse.stop()) _
      (found read value => read = [] ∧ ∃ (word: Text) => found = Some (word, value))
      (Parse.readsFindWord choices.toList)
      (match
        | Some (word, value) => Parse.readsWeaken (Parse.readsPure value) (read v both =>
          Both both.left (Witness word (rewrite And.right both)))
        | None => Parse.readsThenStop (() => Parse.noteWords choices) _))
    (read value h =>
      match h with
        | Witness firstRead
            (Witness nextRead (Witness found (Both split (Both picked (Both none (Witness word same)))))) =>
          match (rewrite same at picked then picked: Parse.Picked choices.toList firstRead (word, value)) with
            | Both member wordRead =>
              Witness word (Both member (rewrite split, none, List.appendNil firstRead, wordRead)))

--| `lines p`: one value per line, line breaks between.
theorem Parse.readsLines ∀ [inv: Parse.Invariant Char] (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.lines p) (Parse.SepBy spec (read u => Parse.LineBreak read)) :=
  Parse.readsSepBy1 p Parse.newline spec _ reads Parse.readsNewline

--| `grid cell`: rows of one or more cells, line breaks between.
theorem Parse.readsGrid ∀ [inv: Parse.Invariant Char] (cell: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv cell spec):
    Parse.ReadsIn inv
      (() => Parse.grid cell)
      (Parse.SepBy (read row => Parse.Each spec read row.toList) (read u => Parse.LineBreak read)) :=
  Parse.readsLines _ _ (Parse.readsMany1 cell spec reads)

--| What `looseRow cell` reads: its cells, then a line break or nothing.
def Parse.LooseRow (spec: List Char → a → Prop) (read: List Char) (cells: List a): Prop :=
  ∃ (cellsRead: List Char) => ∃ (endRead: List Char) => read = cellsRead ++ endRead
    ∧ Parse.Each spec cellsRead cells
    ∧ (endRead = [] ∨ Parse.LineBreak endRead)

theorem Parse.readsLooseRow ∀ [inv: Parse.Invariant Char] (cell: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv cell spec):
    Parse.ReadsIn inv (() => Parse.looseRow cell) (Parse.LooseRow spec) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.mark())
      (at =>
        if at.left == 0 then Empty.absurd Parse.stop()
        else
          let cells := Parse.many cell
          Parse.lineEnd()
          cells) _
      (at => Parse.LooseRow spec)
      Parse.readsMark
      (at =>
        Parse.readsIf _
          (() => Empty.absurd Parse.stop())
          (() =>
            let cells := Parse.many cell
            Parse.lineEnd()
            cells) _
          (Parse.readsStop _)
          (Parse.readsWeaken
            (Parse.readsBind
              (() => Parse.many cell)
              (cells =>
                Parse.lineEnd()
                cells) _
              (cells read row => (read = [] ∨ Parse.LineBreak read) ∧ row = cells)
              (Parse.readsMany cell spec reads)
              (cells =>
                Parse.readsWeaken (Parse.readsMap Parse.lineEnd (u => cells) _ Parse.readsLineEnd) (read row h =>
                  match h with | Witness u (Both ends same) => Both ends same)))
            (read row h =>
              match h with
                | Witness cellsRead (Witness endRead (Witness cells (Both split (Both each (Both ends same))))) =>
                  Witness cellsRead (Witness endRead (Both split (Both (rewrite same then each) ends)))))))
    (read row h => match Parse.thenNothing (at => Parse.LooseRow spec) read row h with | Witness at holds => holds)

--| `looseGrid cell`: one row per line, each its cells and its line break.
theorem Parse.readsLooseGrid ∀ [inv: Parse.Invariant Char] (cell: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv cell spec):
    Parse.ReadsIn inv (() => Parse.looseGrid cell) (Parse.Each (Parse.LooseRow spec)) :=
  Parse.readsMany _ _ (Parse.readsLooseRow cell spec reads)

--| One line of `eachLine`, read.
theorem Parse.eachLineOne ∀ (index: Nat) (line: Text) (parser: () → {Parse Char} a) (value: a)
    (h: Fail.toResult (() =>
      let chars := line.toList
      match Parse.whole chars parser with
        | Ok value => value
        | Err failure =>
          Fail.fail
            "line ${index + 1}, column ${failure.offset + 1}: ${failure.describe chars "the end of the line" "a line break"}")
      = Ok value):
    Parse.whole line.toList parser = Ok value :=
  match e: Parse.whole line.toList parser with | Ok v => rewrite Result.okInjective h

--| `eachLine input p` succeeded: one value per line, each `spec` of all of
--| its line.
theorem Parse.eachLineReads ∀ (input: Text) (p: () → {Parse Char} a) (spec: List Char → a → Prop) (values: List a)
    (h: Fail.toResult (() => Parse.eachLine input p) = Ok values)
    (reads: Parse.Reads p spec):
    List.All2 spec (input.lines.map Text.toList) values :=
  let traversed := rewrite Fail.toResultMap _ input.lines.withIndex at h then h
  List.all2MapLeft Text.toList spec input.lines values
    (List.all2WithIndex
      (line v => spec line.toList v)
      0
      input.lines
      values
      (Result.traverseAll2 _
        (entry v => spec entry.snd.toList v)
        (entry v read =>
          match entry with
            | (index, line) => Parse.wholeReads line.toList p spec v reads (Parse.eachLineOne index line p v read))
        input.lines.withIndex
        values
        traversed))

--| The search `pick` makes over `values`' pairs, then `next` on what it found.
def Parse.thenPairs (values: List a) (word: a → Text) (next: Option (Text, a) → {Parse Char} b): {Parse Char} b :=
  let found := List.find (values.map (value => (word value, value))) (choice =>
    Parse.literal { items = choice.fst.toList, same = Text.sameChar })
  next found

--| The search `pickBy` makes over `values`, then `next` on what it found, paired.
def Parse.thenWords (values: List a) (word: a → Text) (next: Option (Text, a) → {Parse Char} b): {Parse Char} b :=
  let found := List.find values (value => Parse.literal { items = (word value).toList, same = Text.sameChar })
  next (found.map (value => (word value, value)))

--| Searching the pairs is searching the values and pairing the one found,
--| whatever comes next: the words are read in the same order. (By induction:
--| each step reads the first word, then goes on with the rest.)
theorem Parse.thenPairsIsWords ∀ (values: List a) (word: a → Text) (next: Option (Text, a) → {Parse Char} b):
    Parse.thenPairs values word next = Parse.thenWords values word next :=
  match values with
    | [] => byComputing
    | [x, ..rest] =>
      Eq.cong
        (Effect.Comp.Call _)
        (Quot.funext _ _ _ _ (match
          | True => byComputing
          | False => Parse.thenPairsIsWords rest word next))

--| What `pick` does with the pair its search found, over `values`' pairs.
def Parse.pickFound (values: NonEmptyList a) (word: a → Text) (found: Option (Text, a)): {Parse Char} a :=
  match found with
    | Some (_, value2) => value2
    | None =>
      Parse.noteWords (values.map (value => (word value, value)))
      Empty.absurd Parse.stop()

--| [`Parse.pickFound`] on the pair made from what `pickBy`'s search found.
def Parse.pickFoundPaired (values: NonEmptyList a) (word: a → Text) (found: Option a): {Parse Char} a :=
  Parse.pickFound values word (found.map (value => (word value, value)))

--| `pickBy` is `pick` over the values' pairs: the same word read, the same
--| value given, the same words expected where none comes next.
theorem Parse.pickByIsPick ∀ (values: NonEmptyList a) (word: a → Text):
    Parse.pickBy values word = Parse.pick (values.map (value => (word value, value))) :=
  Eq.cong
    (Effect.Comp.Call _)
    (Quot.funext _ _ _ _ (match
      | True => byComputing
      | False =>
        (Eq.trans
          (Parse.thenPairsIsWords values.tail word (Parse.pickFound values word))
          (Eq.cong
            [x := Parse.pickFoundPaired values word]
            [y := Parse.pickByFound values word]
            (Effect.bind _)
            (Quot.funext _ _ (Parse.pickFoundPaired values word) (Parse.pickByFound values word) (match
              | None => rewrite List.mapMap values.tail Pair.fst (value => (word value, value))
              | Some found => byComputing)))).flipped))

--| `pick` over values each with its own word, `word x` for `x`: it reads one
--| of the values' words and gives that value. A table made from a printer
--| this way makes the parser's guarantee a fact about the printer.
theorem Parse.readsPickBy ∀ [inv: Parse.Invariant Char] (values: NonEmptyList a) (word: a → Text):
    Parse.ReadsIn inv (() => Parse.pick (values.map (value => (word value, value)))) (read value =>
      value ∈ values.toList ∧ read = (word value).toList) :=
  Parse.readsWeaken (Parse.readsPick (values.map (value => (word value, value)))) (read value h =>
    match h with
      | Witness found (Both member same) =>
        match List.memMapElim
          (value => (word value, value))
          (found, value)
          values.toList
          (rewrite NonEmptyList.mapToList values (value => (word value, value)) at member then member) with
          | Witness original (Both isIn made) =>
            let valueSame: original = value := Pair.mkInjectiveSnd made
            let wordSame: word original = found := Pair.mkInjectiveFst made
            rewrite <- valueSame then Both isIn (rewrite same, <- wordSame))

--| [`Parse.readsPickBy`] for [`Parse.pickBy`] itself: it reads one value's
--| word and gives that value.
theorem Parse.readsPickedBy ∀ [inv: Parse.Invariant Char] (values: NonEmptyList a) (word: a → Text):
    Parse.ReadsIn inv (() => Parse.pickBy values word) (read value =>
      value ∈ values.toList ∧ read = (word value).toList) :=
  rewrite Parse.pickByIsPick values word then Parse.readsPickBy values word

--| A repetition each of whose parts is one character, `f` of its value,
--| read the values' characters.
theorem Parse.eachChars ∀ (f: a → Char) (read: List Char) (values: List a)
    (each: Parse.Each (read value => read = [f value]) read values):
    read = values.map f :=
  match values with
    | [] => each
    | [value, ..values] =>
      match each with
        | Witness first (Witness rest (Both split (Both one others))) =>
          rewrite split, one, Parse.eachChars f rest values others

--| `line text p` succeeded: `p` read all of `text` but a final line break.
theorem Parse.lineReads ∀ (text: Text) (p: () → {Parse Char} a) (spec: List Char → a → Prop) (value: a)
    (h: Fail.toResult (() => Parse.line text p) = Ok value)
    (reads: Parse.Reads p spec):
    ∃ (read: List Char) => ∃ (ending: List Char) => text.toList = read ++ ending
      ∧ spec read value
      ∧ (ending = [] ∨ Parse.LineBreak ending) :=
  let readsAll :=
    Parse.readsBind p
      (value =>
        let finalLineBreak := Parse.optional Parse.newline
        value)
      spec _
      reads
      (v => Parse.readsMap (() => Parse.optional Parse.newline) (found => v) _ (Parse.readsOptional Parse.readsNewline))
  match Parse.wholeReads text.toList
    (() => Parse.withFinalLineBreak p) _
    value
    readsAll
    (Parse.runnerOk text.toList (() => Parse.withFinalLineBreak p) (Parse.lineMessage text.toList) value h) with
    | Witness read (Witness ending (Witness v (Both split (Both holds (Witness found (Both ends same)))))) =>
      Witness read (Witness ending (Both split (Both (rewrite same then holds) (Parse.lineEnding ending found ends))))

theorem Parse.lineEnding ∀ (ending: List Char) (found: Option ())
    (none: Parse.Maybe (read u => Parse.LineBreak read) ending found):
    ending = [] ∨ Parse.LineBreak ending :=
  match found, none with
    | None, none => Inl none
    | Some u, breaks => Inr breaks

theorem Parse.readsExtraBlankLine ∀ [inv: Parse.Invariant Char] (start: Parse.Mark Char) (spec: List Char → () → Prop):
    Parse.ReadsIn inv (() => Parse.extraBlankLine start) spec :=
  Parse.readsThenStop
    (() => (Parse.reset start; Parse.newline(); Parse.note (Message "expected the end of the input, got a blank line")))
    spec

--| `withFinalLineBreaks (() => v)` reads final line breaks, and gives `v`.
theorem Parse.readsFinalLineBreaks ∀ [inv: Parse.Invariant Char] (v: a):
    Parse.ReadsIn inv (() => Parse.withFinalLineBreaks (() => v)) (read w =>
      read.all (char => char == '\n' ∨ char == '\r') = True ∧ w = v) :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.mark())
      (start =>
        let finalLineBreaks := Parse.span (char => char == '\n' ∨ char == '\r')
        if finalLineBreaks == [] then Parse.note (Expected "a line break")
        else if finalLineBreaks == ['\n'] then ()
        else if finalLineBreaks == ['\r', '\n'] then ()
        else if start.left == finalLineBreaks.length then ()
        else Parse.extraBlankLine start
        v)
      (read m => read = [])
      (start read w => read.all (char => char == '\n' ∨ char == '\r') = True ∧ w = v)
      Parse.readsMark
      (start =>
        Parse.readsWeaken
          (Parse.readsBind _ _ _ (breaks read w => read = [] ∧ w = v) (Parse.readsSpan _) (breaks =>
            Parse.readsWeaken
              (Parse.readsBind _ _
                (read u => read = [])
                (u read w => read = [] ∧ w = v)
                (Parse.readsIf
                  (breaks == [])
                  (() => Parse.note (Expected "a line break"))
                  (() =>
                    if breaks == ['\n'] then ()
                    else if breaks == ['\r', '\n'] then ()
                    else if start.left == breaks.length then ()
                    else Parse.extraBlankLine start)
                  (read u => read = [])
                  (Parse.readsNote (Expected "a line break"))
                  (Parse.readsIf
                    (breaks == ['\n'])
                    (() => ())
                    (() =>
                      if breaks == ['\r', '\n'] then ()
                      else if start.left == breaks.length then ()
                      else Parse.extraBlankLine start)
                    (read u => read = [])
                    (Parse.readsWeaken (Parse.readsPure ()) (read u h => h.left))
                    (Parse.readsIf
                      (breaks == ['\r', '\n'])
                      (() => ())
                      (() => if start.left == breaks.length then () else Parse.extraBlankLine start)
                      (read u => read = [])
                      (Parse.readsWeaken (Parse.readsPure ()) (read u h => h.left))
                      (Parse.readsIf
                        (start.left == breaks.length)
                        (() => ())
                        (() => Parse.extraBlankLine start)
                        (read u => read = [])
                        (Parse.readsWeaken (Parse.readsPure ()) (read u h => h.left))
                        (Parse.readsExtraBlankLine start _)))))
                (u => Parse.readsPure v))
              (read w h =>
                match h with
                  | Witness firstRead (Witness nextRead (Witness u (Both split (Both none (Both none2 same))))) =>
                    Both (rewrite split, none, none2) same)))
          (read w h =>
            match h with
              | Witness firstRead
                  (Witness nextRead (Witness breaks (Both split (Both (Both taken all) (Both none same))))) =>
                Both (rewrite split, none, List.appendNil firstRead, taken then all) same)))
    (read w h =>
      match h with
        | Witness firstRead (Witness nextRead (Witness m (Both split (Both none holds)))) =>
          rewrite split, none then holds)

--| `all input p` succeeded: `p` read all of `input` but final line breaks.
theorem Parse.allReads ∀ (input: Text) (p: () → {Parse Char} a) (spec: List Char → a → Prop) (value: a)
    (h: Fail.toResult (() => Parse.all input p) = Ok value)
    (reads: Parse.Reads p spec):
    ∃ (read: List Char) => ∃ (ending: List Char) => input.toList = read ++ ending
      ∧ spec read value
      ∧ ending.all (char => char == '\n' ∨ char == '\r') = True :=
  let readsAll :=
    Parse.readsBind p
      (value => Parse.withFinalLineBreaks (() => value))
      spec
      (v read w => read.all (char => char == '\n' ∨ char == '\r') = True ∧ w = v)
      reads
      Parse.readsFinalLineBreaks
  match Parse.wholeReads input.toList
    (() => Parse.withFinalLineBreaks p) _
    value
    readsAll
    (Parse.runnerOk input.toList (() => Parse.withFinalLineBreaks p) (Parse.allMessage input.toList) value h) with
    | Witness read (Witness ending (Witness v (Both split (Both holds (Both all same))))) =>
      Witness read (Witness ending (Both split (Both (rewrite same then holds) all)))

--| What `int` reads: digits, with an optional '+' or '-' in front.
def Parse.IntRead (read: List Char) (n: Int): Prop :=
  ∃ (digits: List Char) => digits ≠ []
    ∧ digits.all Parse.isDigit = True
    ∧ ((read = ['-', ..digits] ∧ n = -(Parse.digitsValue digits).toInt)
      ∨ (read = ['+', ..digits] ∧ n = (Parse.digitsValue digits).toInt)
      ∨ (read = digits ∧ n = (Parse.digitsValue digits).toInt))

theorem Parse.readsInt [inv: Parse.Invariant Char]: Parse.ReadsIn inv Parse.int Parse.IntRead :=
  Parse.readsWeaken
    (Parse.readsBind
      (() => Parse.literal { items = ['-'], same = Text.sameChar })
      (negative =>
        if negative then -(Parse.nat().toInt)
        else if Parse.literal { items = ['+'], same = Text.sameChar } then Parse.nat().toInt
        else Parse.nat().toInt) _
      (negative read n =>
        ∃ (digits: List Char) => digits ≠ []
          ∧ digits.all Parse.isDigit = True
          ∧ ((negative = True ∧ read = digits ∧ n = -(Parse.digitsValue digits).toInt)
            ∨ (negative = False
              ∧ ((read = ['+', ..digits] ∧ n = (Parse.digitsValue digits).toInt)
                ∨ (read = digits ∧ n = (Parse.digitsValue digits).toInt)))))
      (Parse.readsLiteral { items = ['-'], same = Text.sameChar } Text.sameCharSound)
      (match
        | True =>
          Parse.readsWeaken
            (Parse.readsMap (() => Parse.nat().toInt) (i => -i) _ (Parse.readsMap Parse.nat (.toInt) _ Parse.readsNat))
            (read n h =>
              match h with
                | Witness i (Both (Witness m (Both (Both some (Both all value)) made)) negated) =>
                  Witness read
                    (Both some (Both all (Inl (Both byComputing (Both byComputing (rewrite negated, made, value)))))))
        | False =>
          Parse.readsWeaken
            (Parse.readsBind
              (() => Parse.literal { items = ['+'], same = Text.sameChar })
              (plus => if plus then Parse.nat().toInt else Parse.nat().toInt) _
              (plus read n =>
                ∃ (digits: List Char) => digits ≠ []
                  ∧ digits.all Parse.isDigit = True
                  ∧ read = digits
                  ∧ n = (Parse.digitsValue digits).toInt)
              (Parse.readsLiteral { items = ['+'], same = Text.sameChar } Text.sameCharSound)
              (match
                | True => Parse.readsWeaken (Parse.readsMap Parse.nat (.toInt) _ Parse.readsNat) (read n h =>
                  match h with
                    | Witness m (Both (Both some (Both all value)) made) =>
                      Witness read (Both some (Both all (Both byComputing (rewrite made, value)))))
                | False => Parse.readsWeaken (Parse.readsMap Parse.nat (.toInt) _ Parse.readsNat) (read n h =>
                  match h with
                    | Witness m (Both (Both some (Both all value)) made) =>
                      Witness read (Both some (Both all (Both byComputing (rewrite made, value)))))))
            (read n h =>
              match h with
                | Witness plusRead
                    (Witness digitsRead
                      (Witness plus
                        (Both split (Both literal (Witness digits (Both some (Both all (Both same value)))))))) =>
                  match plus with
                    | True =>
                      Witness digits
                        (Both some
                          (Both all (Inr (Both byComputing (Inl (Both (rewrite split, literal, same) value))))))
                    | False =>
                      Witness digits
                        (Both some
                          (Both all (Inr (Both byComputing (Inr (Both (rewrite split, literal, same) value)))))))))
    (read n h =>
      match h with
        | Witness firstRead
            (Witness nextRead
              (Witness negative (Both split (Both literal (Witness digits (Both nonEmpty (Both all choice))))))) =>
          match choice with
            | Inl (Both isTrue (Both sameRead value)) =>
              Witness digits (Both nonEmpty (Both all (Inl (Both (rewrite split, literal, isTrue, sameRead) value))))
            | Inr (Both isFalse inner) =>
              match inner with
                | Inl (Both plus value) =>
                  Witness digits
                    (Both nonEmpty (Both all (Inr (Inl (Both (rewrite split, literal, isFalse, plus) value)))))
                | Inr (Both noSign value) =>
                  Witness digits
                    (Both nonEmpty (Both all (Inr (Inr (Both (rewrite split, literal, isFalse, noSign) value))))))

--| `sectionLineFrom start q` that let the rest succeed: `q` succeeded on
--| its own. It passes each of `q`'s operations on, and adds a note only
--| when `q` stops.
theorem Parse.runFromSectionLineFromOkTree ∀ (q: () → {Parse Char} a)
    (tree: Effect.AlwaysTree (x => Unit) (q ()))
    (start: Parse.Mark Char) (s: Parse.State Char) (k: a → {Parse Char} b) (w: b)
    (h: Parse.runFrom s (() => k (Parse.sectionLineFrom start q)) = Ok w):
    ∃ (v: a) => ∃ (after: Parse.State Char) => Parse.runFrom s (() => (q(), Parse.mark())) = Ok (v, after.at)
      ∧ Parse.runFrom after (() => k v) = Ok w :=
  match reify q with
    | return x => Witness x (Witness s (Both byComputing h))
    | Parse.span passes, r =>
      match tree with
        | AlwaysCall later =>
          Parse.runFromSectionLineFromOkTree
            (() => r (s.span passes).fst)
            (later (s.span passes).fst)
            start
            (s.span passes).snd
            k
            w
            h
    | Parse.next passes, r =>
      match tree with
        | AlwaysCall later =>
          rewrite Parse.runFromNext s passes (y => (r y, Parse.mark())) then
            Parse.runFromSectionLineFromOkTree
              (() => r (s.next passes).fst)
              (later (s.next passes).fst)
              start
              (s.next passes).snd
              k
              w
              (Eq.trans (Parse.runFromNext s passes _).flipped h)
    | Parse.literal literal, r =>
      match tree with
        | AlwaysCall later =>
          rewrite Parse.runFromLiteral s literal (y => (r y, Parse.mark())) then
            Parse.runFromSectionLineFromOkTree
              (() => r (s.literal literal).fst)
              (later (s.literal literal).fst)
              start
              (s.literal literal).snd
              k
              w
              (Eq.trans (Parse.runFromLiteral s literal _).flipped h)
    | Parse.mark u, r =>
      match tree with
        | AlwaysCall later => Parse.runFromSectionLineFromOkTree (() => r s.at) (later s.at) start s k w h
    | Parse.reset at, r =>
      match tree with
        | AlwaysCall later => Parse.runFromSectionLineFromOkTree (() => r ()) (later ()) start { s | at } k w h
    | Parse.note problem, r =>
      match tree with
        | AlwaysCall later => Parse.runFromSectionLineFromOkTree (() => r ()) (later ()) start (s.note problem) k w h
    | Parse.stop u, r => (Result.errNotOk h).impossible
    | Parse.fatal message, r => (Result.errNotOk h).impossible

--| `sectionLine p` reads what `p` read.
theorem Parse.readsSectionLine ∀ [inv: Parse.Invariant Char] (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.sectionLine p) spec :=
  Parse.readsInOfRuns (total state value after fine honest h =>
    match Parse.runFromSectionLineFromOkTree p
      (Effect.Always.tree (x => Unit) (p ()) (Effect.alwaysUnit (p ())))
      state.at
      state
      (x => (x, Parse.mark()))
      (value, after)
      h with
      | Witness v (Witness middle (Both ran rest)) =>
        Parse.readsFromRun p spec reads total state value after fine honest v middle ran rest)

--| What `blankLine` reads: a line break, spaces and tabs, a line break.
def Parse.BlankLine (read: List Char): Prop :=
  ∃ (first: List Char) => ∃ (middle: List Char) => ∃ (last: List Char) => read = first ++ (middle ++ last)
    ∧ Parse.LineBreak first
    ∧ middle.all Parse.isSpace = True
    ∧ Parse.LineBreak last

theorem Parse.readsBlankLine [inv: Parse.Invariant Char]:
    Parse.ReadsIn inv Parse.blankLine (read u => Parse.BlankLine read) :=
  Parse.readsLabelWhole "a blank line"
    (() =>
      Parse.newline()
      Parse.spaces()
      Parse.newline()) _
    (Parse.readsWeaken
      (Parse.readsBind Parse.newline
        (u =>
          Parse.spaces()
          Parse.newline()) _
        (u => Parse.Then (read u => read.all Parse.isSpace = True) (u read v => Parse.LineBreak read))
        Parse.readsNewline
        (u =>
          Parse.readsBind Parse.spaces
            (u => Parse.newline()) _
            (u read v => Parse.LineBreak read)
            Parse.readsSpaces
            (u => Parse.readsNewline)))
      (read u h =>
        match h with
          | Witness first (Witness rest (Witness u1 (Both split (Both breaks inner)))) =>
            match inner with
              | Witness middle (Witness last (Witness u2 (Both split2 (Both spaced breaks2)))) =>
                Witness first
                  (Witness middle (Witness last (Both (rewrite split, split2) (Both breaks (Both spaced breaks2)))))))

--| `sections p`: `p`'s blocks, a blank line between each two.
theorem Parse.readsSections ∀ [inv: Parse.Invariant Char] (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.sections p) (Parse.SepBy spec (read u => Parse.BlankLine read)) :=
  Parse.readsSepBy1 p Parse.blankLine spec _ reads Parse.readsBlankLine

--| What `section p` reads: one value per line, line breaks between, then a
--| blank line.
def Parse.Section (spec: List Char → a → Prop) (read: List Char) (values: NonEmptyList a): Prop :=
  ∃ (linesRead: List Char) => ∃ (blankRead: List Char) => read = linesRead ++ blankRead
    ∧ Parse.SepBy spec (part _ => Parse.LineBreak part) linesRead values
    ∧ Parse.BlankLine blankRead

theorem Parse.readsSection ∀ [inv: Parse.Invariant Char] (p: () → {Parse Char} a) (spec: List Char → a → Prop)
    (reads: Parse.ReadsIn inv p spec):
    Parse.ReadsIn inv (() => Parse.section p) (Parse.Section spec) :=
  Parse.readsWeaken
    (Parse.readsBind p
      (first =>
        let rest := Parse.many (() =>
          Parse.newline()
          Parse.sectionLine p)
        Parse.blankLine()
        NonEmptyList.cons first rest)
      spec
      (first =>
        Parse.Then (Parse.Each (Parse.Then (read u => Parse.LineBreak read) (u => spec))) (rest read values =>
          Parse.BlankLine read ∧ values = NonEmptyList.cons first rest))
      reads
      (first =>
        Parse.readsBind
          (() =>
            Parse.many (() =>
              Parse.newline()
              Parse.sectionLine p))
          (rest =>
            Parse.blankLine()
            NonEmptyList.cons first rest) _
          (rest read values => Parse.BlankLine read ∧ values = NonEmptyList.cons first rest)
          (Parse.readsMany _ _
            (Parse.readsBind Parse.newline (u => Parse.sectionLine p) _ (u => spec) Parse.readsNewline (u =>
              Parse.readsSectionLine p spec reads)))
          (rest =>
            Parse.readsWeaken
              (Parse.readsMap Parse.blankLine (u => NonEmptyList.cons first rest) _ Parse.readsBlankLine)
              (read values h => match h with | Witness u (Both blank same) => Both blank same))))
    (read values h =>
      match h with
        | Witness firstRead (Witness restRead (Witness first (Both split (Both holds inner)))) =>
          match inner with
            | Witness eachRead (Witness blankRead (Witness rest (Both split2 (Both each (Both blank same))))) =>
              Witness
                (firstRead ++ eachRead)
                (Witness blankRead
                  (Both
                    (rewrite split, split2, List.appendAssoc firstRead eachRead blankRead)
                    (Both
                      (rewrite same then
                        Witness firstRead
                          (Witness eachRead (Witness first (Both byComputing (Both holds (Both byComputing each))))))
                      blank))))

-- `sections` over the lines of the input (SW-1401).

--| A line break between `read` and what follows it ends a line there,
--| whichever of "\n" and "\r\n" it is: the lines are those of `read` with
--| its break, then those of the rest.
theorem Parse.linesBreak ∀ (read first rest: List Char)
    (breaks: Parse.LineBreak first):
    Text.lines (MkText (read ++ (first ++ rest))) = Text.lines (MkText (read ++ first)) ++ Text.lines (MkText rest) :=
  match breaks with
    | Inl feed => rewrite feed then Text.linesAppend read rest
    | Inr both =>
      rewrite both then
        calc (MkText (read ++ ['\r', '\n', ..rest])).lines
          _ = (MkText ((read ++ ['\r']) ++ ['\n', ..rest])).lines :=
            Eq.cong (l => Text.lines (MkText l)) (Eq.flipped (List.appendAssoc read ['\r'] ['\n', ..rest]))
          _ = (MkText ((read ++ ['\r']) ++ ['\n'])).lines ++ (MkText rest).lines :=
            Text.linesAppend (read ++ ['\r']) rest
          _ = (MkText (read ++ ['\r', '\n'])).lines ++ (MkText rest).lines :=
            Eq.cong (l => Text.lines (MkText l) ++ Text.lines (MkText rest)) (List.appendAssoc read ['\r'] ['\n'])

--| `read`, a blank line, and `rest`: the lines of `read` with its line
--| break, a line of the blank line's spaces and tabs, and the lines of the
--| rest. The blank line's own breaks are `first` and `last`.
theorem Parse.linesBlank ∀ (read first middle last rest: List Char)
    (firstBreak: Parse.LineBreak first)
    (spaced: middle.all Parse.isSpace = True)
    (lastBreak: Parse.LineBreak last):
    Text.lines (MkText (read ++ (first ++ (middle ++ (last ++ rest)))))
      = Text.lines (MkText (read ++ first)) ++ [MkText middle, ..Text.lines (MkText rest)] :=
  let plain: List.All
    (c => Char.isLineFeedCode (Char.toNat c) = False ∧ Char.isCarriageReturnCode (Char.toNat c) = False)
    middle :=
    List.allImplies _ _ (c isSpace => Text.spaceTabPlain c isSpace) middle (List.allToAll Parse.isSpace middle spaced)
  let onlyLine: Text.lines (MkText (middle ++ (last ++ rest))) = [MkText middle, ..Text.lines (MkText rest)] :=
    match lastBreak with
      | Inl feed => rewrite feed then Text.linesPlainLine middle rest plain
      | Inr both => rewrite both then Text.linesPlainLineReturn middle rest plain
  Eq.trans
    (Parse.linesBreak read first (middle ++ (last ++ rest)) firstBreak)
    (Eq.cong (l => Text.lines (MkText (read ++ first)) ++ l) onlyLine)

--| What `sections` read, as `lines`: the first value's section, a line
--| break, a blank line, then the next section, and so on, the last
--| section's characters followed by `ending`. Each section's `read` is
--| `spec` of its value, and the lines are those of the section with the line
--| break after it, the blank line's spaces and tabs as a line, and the lines
--| of what follows. What the section's lines look like in terms of `read`
--| is [`Text.unlinesLines`] when it has no carriage return.
def Parse.SectionsLines (spec: List Char → a → Prop) (value: a): (values: List a) → (lines: List Text) → Prop
  | [], lines =>
    ∃ (read: List Char) => ∃ (ending: List Char) => spec read value
      ∧ ending.all (char => char == '\n' ∨ char == '\r') = True
      ∧ lines = Text.lines (MkText (read ++ ending))
  | [next, ..more], lines =>
    ∃ (read: List Char) => ∃ (first: List Char) => ∃ (middle: List Char) => ∃ (last: List Char) =>
      ∃ (rest: List Text) => spec read value
        ∧ Parse.LineBreak first
        ∧ middle.all Parse.isSpace = True
        ∧ Parse.LineBreak last
        ∧ lines = Text.lines (MkText (read ++ first)) ++ [MkText middle, ..rest]
        ∧ Parse.SectionsLines spec next more rest

theorem Parse.appendBlank ∀ (first middle last nextRead afterChunk ending: List Char):
    ((((first ++ (middle ++ last)) ++ nextRead) ++ afterChunk) ++ ending)
      = first ++ (middle ++ (last ++ (nextRead ++ (afterChunk ++ ending)))) :=
  rewrite List.appendAssoc ((first ++ (middle ++ last)) ++ nextRead) afterChunk ending,
      List.appendAssoc (first ++ (middle ++ last)) nextRead (afterChunk ++ ending),
      List.appendAssoc first (middle ++ last) (nextRead ++ (afterChunk ++ ending)),
      List.appendAssoc middle last (nextRead ++ (afterChunk ++ ending))

theorem Parse.sectionsLinesEach ∀ (spec: List Char → a → Prop) (ending: List Char)
    (ended: ending.all (char => char == '\n' ∨ char == '\r') = True)
    (rests: List a) (value: a) (read afterFirst: List Char) (holds: spec read value)
    (each: Parse.Each (Parse.Then (read (u: ()) => Parse.BlankLine read) (u => spec)) afterFirst rests):
    Parse.SectionsLines spec value rests (Text.lines (MkText (read ++ (afterFirst ++ ending)))) :=
  match rests with
    | [] => rewrite each then Witness read (Witness ending (Both holds (Both ended byComputing)))
    | [next, ..more] =>
      match each with
        | Witness chunk
            (Witness afterChunk
              (Both split
                (Both
                  (Witness blankRead (Witness nextRead (Witness u (Both split2 (Both blank nextHolds)))))
                  others))) =>
          match blank with
            | Witness first
                (Witness middle (Witness last (Both blankSplit (Both firstBreak (Both spaced lastBreak))))) =>
              let lined: Text.lines (MkText (read ++ (afterFirst ++ ending)))
                = Text.lines (MkText (read ++ first))
                  ++ [MkText middle, ..Text.lines (MkText (nextRead ++ (afterChunk ++ ending)))] :=
                rewrite split, split2, blankSplit, Parse.appendBlank first middle last nextRead afterChunk ending then
                  Parse.linesBlank read first middle last
                    (nextRead ++ (afterChunk ++ ending))
                    firstBreak
                    spaced
                    lastBreak
              rewrite lined then
                Witness read
                  (Witness first
                    (Witness middle
                      (Witness last
                        (Witness
                          (Text.lines (MkText (nextRead ++ (afterChunk ++ ending))))
                          (Both holds
                            (Both firstBreak
                              (Both spaced
                                (Both lastBreak
                                  (Both byComputing
                                    (Parse.sectionsLinesEach spec ending ended more next nextRead afterChunk nextHolds
                                        others))))))))))

--| What `sections` read, followed by `ending`, as lines: the lines of the
--| whole are `SectionsLines`. For a parser that maps `sections p`, such as
--| `Parse.sections p |> .toList`, after [`Parse.allReads`].
theorem Parse.sectionsLinesRead ∀ (spec: List Char → a → Prop) (values: NonEmptyList a) (read ending: List Char)
    (written: Parse.SepBy spec (read u => Parse.BlankLine read) read values)
    (ended: ending.all (char => char == '\n' ∨ char == '\r') = True):
    Parse.SectionsLines spec values.head values.tail (Text.lines (MkText (read ++ ending))) :=
  match written with
    | Witness firstRead (Witness afterFirst (Witness v (Both split (Both holds (Both isHead each))))) =>
      rewrite split, <- isHead, List.appendAssoc firstRead afterFirst ending then
        Parse.sectionsLinesEach spec ending ended values.tail v firstRead afterFirst holds each

--| `Parse.all input (() => Parse.sections p)` succeeded: the input's lines
--| are the sections' lines with a line of spaces and tabs between each two,
--| each section read by `spec` ([`Parse.SectionsLines`]). Nothing is assumed
--| of `spec`, so a section's characters are what `spec` is about, as in
--| [`Parse.allReads`], and its lines are those of the characters with their
--| line break ([`Text.unlinesLines`] gives them back when there is no
--| carriage return).
theorem Parse.sectionsLines ∀ (input: Text) (p: () → {Parse Char} a)
    (spec: List Char → a → Prop) (groups: NonEmptyList a)
    (h: Fail.toResult (() => Parse.all input (() => Parse.sections p)) = Ok groups)
    (reads: Parse.Reads p spec):
    Parse.SectionsLines spec groups.head groups.tail input.lines :=
  match Parse.allReads input (() => Parse.sections p) _ groups h (Parse.readsSections p spec reads) with
    | Witness read (Witness ending (Both split (Both written ended))) =>
      let lined: Text.lines input = Text.lines (MkText (read ++ ending)) :=
        Eq.cong (chars => Text.linesFrom [] [] chars) split
      rewrite lined then Parse.sectionsLinesRead spec groups read ending written ended

--| What `natDigits atLeast atMost` reads: `atLeast` to `atMost` digits, at
--| least one, and it gives their value.
def Parse.DigitsRead (atLeast atMost: Nat) (read: List Char) (n: Nat): Prop :=
  read.all Parse.isDigit = True ∧ 0 < read.length ∧ atLeast ≤ read.length ≤ atMost ∧ n = Parse.digitsValue read

--| [`Parse.readsNatDigits`] from a state whose input is `digits`, all
--| digits, then `rest`, which doesn't start with one. If `natDigits` takes
--| that many digits it reads them all ([`Parse.runFromNatDigitsFits`]),
--| which fixes `value` and `after`; otherwise it fails
--| ([`Parse.runFromNatDigitsMisfit`]), so it can't have given `value`.
theorem Parse.readsNatDigitsSplit ∀ (atLeast atMost total: Nat) (state: Parse.State Char) (value: Nat)
    (after: Parse.Mark Char) (digits rest: List Char)
    (starts: state.at.rest = digits ++ rest)
    (all: digits.all Parse.isDigit = True)
    (stops: rest.takeWhile Parse.isDigit = [])
    (honest: Parse.Honest total state.at)
    (h: Parse.runFrom state (() => (Parse.natDigits atLeast atMost, Parse.mark())) = Ok (value, after)):
    ∃ (read: List Char) => state.at.rest = read ++ after.rest
      ∧ Parse.Honest total after
      ∧ Parse.DigitsRead atLeast atMost read value :=
  match fits: ((0 < digits.length ∧ atLeast ≤ digits.length ≤ atMost): Bool) with
    | True =>
      let ran := rewrite Parse.runFromNatDigitsFits state atLeast atMost digits rest _ starts all stops fits at h
      let same := Result.okInjective ran
      let valueSame: Parse.digitsValue digits = value := Pair.mkInjectiveFst same
      let atSame: (state.advance rest digits.length).at = after := Pair.mkInjectiveSnd same
      let lengths: state.at.rest.length = digits.length + rest.length :=
        rewrite starts then List.lengthAppend digits rest
      Witness digits
        (rewrite <- atSame then
          Both starts
            (Both
              (Both arithmetic arithmetic)
              (Both all (Both arithmetic (Both (Both arithmetic arithmetic) valueSame.flipped)))))
    | False =>
      let failed := rewrite Parse.runFromNatDigitsMisfit state atLeast atMost digits rest _ starts all stops fits at h
      match long: ((atMost < digits.length): Bool) with
        | False => (Result.errNotOk failed).impossible

theorem Parse.readsNatDigits ∀ [inv: Parse.Invariant Char] (atLeast atMost: Nat):
    Parse.ReadsIn inv (() => Parse.natDigits atLeast atMost) (Parse.DigitsRead atLeast atMost) :=
  Parse.readsInOfRuns (total state value after fine honest h =>
    Parse.readsNatDigitsSplit atLeast atMost total state value after
      (state.at.rest.takeWhile Parse.isDigit)
      (state.at.rest.dropWhile Parse.isDigit)
      (List.takeWhileDropWhile Parse.isDigit state.at.rest).flipped
      (List.allTakeWhile Parse.isDigit state.at.rest)
      (List.takeWhileAppendStops Parse.isDigit
        (state.at.rest.takeWhile Parse.isDigit)
        (state.at.rest.dropWhile Parse.isDigit)
        (rewrite List.takeWhileDropWhile Parse.isDigit state.at.rest))
      honest
      h)
