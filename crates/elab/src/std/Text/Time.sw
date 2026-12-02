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

--| Ending a line reverses its characters, at most once.
theorem Text.endLineTimeLe ∀ (line: List Char): Text.endLine.time line ≤ line.length + 5 := match line with
  | [] => byComputing
  | [char, ..chars] =>
    let cr := Char.isCarriageReturnCodeTime (Char.toNat char)
    match ending: Char.isCarriageReturnCode (Char.toNat char) with
      | True => arithmetic [cr, List.reverseOntoTimeIs chars []]
      | False => arithmetic [cr, List.reverseOntoTimeIs [char, ..chars] []]

--| The last line adds at most one line.
theorem Text.lengthLastLine ∀ (line: List Char) (acc: List Text): (Text.lastLine line acc).length ≤ acc.length + 1 :=
  match line with
    | [] => arithmetic
    | [c, ..cs] => arithmetic

--| Keeping the last line reverses its characters.
theorem Text.lastLineTimeLe ∀ (line: List Char) (acc: List Text): Text.lastLine.time line acc ≤ line.length + 4 :=
  match line with
    | [] => byComputing
    | [c, ..cs] => arithmetic [List.reverseOntoTimeIs [c, ..cs] []]

--| `Text.linesFrom` is linear in the characters left, the current line (each
--| line is reversed once, as it ends) and the finished lines (reversed once at
--| the end). Each character costs at most 10 calls: the test for the line feed
--| and the step, with the line ending's reversal paid by the `line.length` term.
--|
--| Proof idea: induction on the characters left, with the sum `10 * chars +
--| line + acc` falling by 10 at each character; a line feed trades the
--| current line's length (paid for by its reversal) for a new finished line.
theorem Text.linesFromTimeLe ∀ (chars line: List Char) (acc: List Text):
    Text.linesFrom.time line acc chars ≤ 10 * chars.length + line.length + acc.length + 10 :=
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
        | True => arithmetic [lf, Text.endLineTimeLe line, Text.linesFromTimeLe rest [] [Text.endLine line, ..acc]]
        | False => arithmetic [lf, Text.linesFromTimeLe rest [char, ..line] acc]

--| `Text.lines` is linear in the text's length.
theorem Text.linesTimeBound: Text.lines.time ∈ Cost.O n where n := text.length :=
  Cost.ofLe _ _ 10 13 (text => arithmetic [Text.linesFromTimeLe (Text.toList text) [] []])
