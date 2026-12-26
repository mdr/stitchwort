--| How long `Text.lines` takes (docs/syntax.md, "Time functions"): linear in
--| the text's length, with the helpers it calls. A file of its own, so that
--| programs that never name a time function don't make these.

--| Testing for the line feed is one call, whatever the code.
theorem Char.isLineFeedCodeTime ∀ (code: Nat): Char.isLineFeedCode.time code = 1 := match code with
  | 10 => byComputing
  | _ => byComputing

--| Testing for the carriage return is one call, whatever the code.
theorem Char.isCarriageReturnCodeTime ∀ (code: Nat): Char.isCarriageReturnCode.time code = 1 := match code with
  | 13 => byComputing
  | _ => byComputing

--| `List.reverseOnto` is one call per element and one for `[]`.
theorem List.reverseOntoTimeIs ∀ (xs acc: List a): List.reverseOnto.time xs acc = xs.length + 1 := match xs with
  | [] => byComputing
  | [x, ..rest] => arithmetic [List.reverseOntoTimeIs rest [x, ..acc]]

--| Ending a line reverses its characters, at most once, and makes a text of
--| them.
theorem Text.endLineTimeLe ∀ (line: List Char): Text.endLine.time line ≤ 2 * line.length + 6 := match line with
  | [] => byComputing
  | [char, ..chars] =>
    let cr := Char.isCarriageReturnCodeTime (Char.toNat char)
    match ending: Char.isCarriageReturnCode (Char.toNat char) with
      | True => arithmetic [List.reverseOntoTimeIs chars [], List.lengthReverseOnto chars []]
      | False => arithmetic [List.reverseOntoTimeIs [char, ..chars] [], List.lengthReverseOnto [char, ..chars] []]

--| The last line adds at most one line.
theorem Text.lengthLastLine ∀ (line: List Char) (acc: List Text): (Text.lastLine line acc).length ≤ acc.length + 1 :=
  match line with
    | [] => arithmetic
    | [c, ..cs] => arithmetic

--| Keeping the last line reverses its characters, and makes a text of them.
theorem Text.lastLineTimeLe ∀ (line: List Char) (acc: List Text): Text.lastLine.time line acc ≤ 2 * line.length + 5 :=
  match line with
    | [] => byComputing
    | [c, ..cs] => arithmetic [List.reverseOntoTimeIs [c, ..cs] [], List.lengthReverseOnto [c, ..cs] []]

--| `Text.linesFrom` is linear in the characters left, the current line (each
--| line is reversed and made a text once, as it ends) and the finished lines
--| (reversed once at the end). Each character costs at most 12 calls: the test
--| for the line feed and the step, with the line's ending paid by the
--| `2 * line.length` term.
--|
--| Proof idea: induction on the characters left, with the sum `12 * chars +
--| 2 * line + acc` falling by at least 10 at each character; a line feed trades the
--| current line's length (paid for by its reversal) for a new finished line.
theorem Text.linesFromTimeLe ∀ (chars line: List Char) (acc: List Text):
    Text.linesFrom.time line acc chars ≤ 12 * chars.length + 2 * line.length + acc.length + 12 :=
  match chars with
    | [] =>
      arithmetic [
        Text.lastLineTimeLe line acc,
        Text.lengthLastLine line acc,
        List.reverseOntoTimeIs (Text.lastLine line acc) []
      ]
    | [char, ..rest] =>
      let lf := Char.isLineFeedCodeTime (Char.toNat char)
      match feed: Char.isLineFeedCode (Char.toNat char) with
        | True => arithmetic [Text.endLineTimeLe line, Text.linesFromTimeLe rest [] [Text.endLine line, ..acc]]
        | False => arithmetic [Text.linesFromTimeLe rest [char, ..line] acc]

--| `Text.lines` is linear in the text's length.
theorem Text.linesTimeBound: Text.lines.time ∈ Cost.O n where n := text.length :=
  Cost.ofLe _ _ 13 16 (text => arithmetic [Text.linesFromTimeLe (Text.toList text) [] []])

--| Testing for ASCII whitespace is one call, whatever the code.
theorem Char.isAsciiSpaceCodeTime ∀ (code: Nat): Char.isAsciiSpaceCode.time code = 1 := match code with
  | 9 => byComputing
  | 10 => byComputing
  | 11 => byComputing
  | 12 => byComputing
  | 13 => byComputing
  | 32 => byComputing
  | _ => byComputing

--| Testing for the whitespace below U+2000 is one call, whatever the code.
theorem Char.isWhitespaceLowTime ∀ (code: Nat): Char.isWhitespaceLow.time code = 1 := match code with
  | 133 => byComputing
  | 160 => byComputing
  | 5760 => byComputing
  | _ => byComputing

--| Testing for the whitespace above U+200A is one call, whatever the code.
theorem Char.isWhitespaceHighTime ∀ (code: Nat): Char.isWhitespaceHigh.time code = 1 := match code with
  | 8232 => byComputing
  | 8233 => byComputing
  | 8239 => byComputing
  | 8287 => byComputing
  | 12288 => byComputing
  | _ => byComputing

--| Testing a code for whitespace takes at most 6 calls: three comparisons
--| to find the range, and a test of at most one call.
theorem Char.isWhitespaceCodeTimeLe ∀ (code: Nat): Char.isWhitespaceCode.time code ≤ 8 :=
  let ascii := Char.isAsciiSpaceCodeTime code
  let low := Char.isWhitespaceLowTime code
  let high := Char.isWhitespaceHighTime code
  match above: Nat.leq 8192 code with
    | True =>
      match inside: Nat.leq code 8202 with
        | True => byComputing
        | False => arithmetic
    | False =>
      match small: Nat.leq code 32 with
        | True => arithmetic
        | False => arithmetic

--| Testing a character for whitespace takes at most 12 calls.
theorem Char.isWhitespaceTimeLe ∀ (char: Char): Char.isWhitespace.time char ≤ 12 :=
  arithmetic [Char.isWhitespaceCodeTimeLe (Char.toNat char)]

--| `Text.dropSpaces` tests each character it drops: at most 15 calls a
--| character, and one for the end or the first character kept.
theorem Text.dropSpacesTimeLe ∀ (chars: List Char): Text.dropSpaces.time chars ≤ 15 * chars.length + 15 :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let tested := Char.isWhitespaceTimeLe char
      match space: Char.isWhitespace char with
        | True => arithmetic [Text.dropSpacesTimeLe rest]
        | False => arithmetic

--| `Text.trim` drops the whitespace at each end, with two reversals, of the
--| text's characters, and makes a text of what is left: linear in the text's
--| length.
--|
--| Proof idea: each of the four walks is linear in the characters it is
--| given, and trimming never adds characters ([`Text.lengthDropSpaces`]),
--| so each is linear in the original text's.
theorem Text.trimTimeLe ∀ (text: Text): Text.trim.time text ≤ 66 * text.length + 66 :=
  let chars := Text.toList text
  let first := Text.dropSpacesTimeLe chars
  let firstSize := Text.lengthDropSpaces chars
  let back := List.reverseOntoTimeIs (Text.dropSpaces chars) []
  let backSize := List.lengthReverseOnto (Text.dropSpaces chars) []
  let second := Text.dropSpacesTimeLe (List.reverseOnto (Text.dropSpaces chars) [])
  let secondSize := Text.lengthDropSpaces (List.reverseOnto (Text.dropSpaces chars) [])
  let last := List.reverseOntoTimeIs (Text.dropSpaces (List.reverseOnto (Text.dropSpaces chars) [])) []
  let lastSize := List.lengthReverseOnto (Text.dropSpaces (List.reverseOnto (Text.dropSpaces chars) [])) []
  arithmetic

--| `Text.trim` is linear in the text's length.
theorem Text.trimTimeBound: Text.trim.time ∈ Cost.O n where n := text.length :=
  Cost.ofLe _ _ 66 66 (text => Text.trimTimeLe text)

--| Reading a character as a digit takes at most 7 calls: two range tests on
--| its code.
theorem Char.digitValueTimeAtMost ∀ (char: Char): Char.digitValue.time char ≤ 7 := match char with
  | MkChar code valid =>
    match low: 48 <= code with
      | True =>
        match high: code <= 57 with
          | True => byComputing
          | False => byComputing
      | False => byComputing

--| `Text.readDigits` reads each character as a digit, up to the first that
--| isn't one: at most 11 calls a character, and one for the end.
theorem Text.readDigitsTimeAtMost ∀ (acc: Nat) (chars: List Char):
    Text.readDigits.time acc chars ≤ 11 * chars.length + 1 :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let digit := Char.digitValueTimeAtMost char
      match value: char.digitValue with
        | None => arithmetic
        | Some d => arithmetic [Text.readDigitsTimeAtMost (acc * 10 + d) rest]

--| `Text.toNat` is linear in the text's length.
theorem Text.toNatTimeAtMost ∀ (text: Text): Text.toNat.time text ≤ 12 * text.length + 3 := match text with
  | MkText [] => byComputing
  | MkText [char, ..chars] => arithmetic [Text.readDigitsTimeAtMost 0 [char, ..chars]]

--| `Text.append` reads both texts, walks the left one and makes a text of
--| the two: three calls per character on the left, two per character on the
--| right, and seven more.
theorem Text.appendTimeIs ∀ (a b: Text): Text.append.time a b = 3 * a.length + 2 * b.length + 7 := match a, b with
  | MkText xs, MkText ys => arithmetic [List.appendTimeIs xs ys, List.lengthAppend xs ys]
