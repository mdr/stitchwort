--| How many pieces text functions make, as the sizes of their results
--| (docs/proposals/aoc-2026-bounds.md): a text has at most one line more
--| than it has characters, trimming never adds characters, and a repeated
--| text is as many times as long. These give
--| the sizes a time bound in the input's length needs for what comes after
--| `lines`, `trim` or `repeat`.

--| The lines `Text.linesFrom` gives are at most the finished lines, one for
--| the current line, and one per remaining character.
theorem Text.lengthLinesFrom ∀ (chars line: List Char) (acc: List Text):
    (Text.linesFrom line acc chars).length ≤ acc.length + chars.length + 1 :=
  match chars with
    | [] =>
      match line with
        | [] => arithmetic [List.lengthReverseOnto acc []]
        | [c, ..cs] => arithmetic [List.lengthReverseOnto [MkText (List.reverseOnto [c, ..cs] []), ..acc] []]
    | [char, ..rest] =>
      match feed: Char.isLineFeedCode (Char.toNat char) with
        | True => arithmetic [Text.lengthLinesFrom rest [] [Text.endLine line, ..acc]]
        | False => arithmetic [Text.lengthLinesFrom rest [char, ..line] acc]

--| A text has at most one more line than characters.
theorem Text.lengthLines ∀ (text: Text): text.lines.length ≤ text.length + 1 :=
  Text.lengthLinesFrom (Text.toList text) [] []

--| Ending a line never adds characters: it drops a carriage return, if any.
theorem Text.lengthEndLine ∀ (line: List Char): (Text.endLine line).length ≤ line.length := match line with
  | [] => byComputing
  | [char, ..chars] =>
    match ending: Char.isCarriageReturnCode (Char.toNat char) with
      | True => arithmetic [List.lengthReverseOnto chars []]
      | False => arithmetic [List.lengthReverseOnto [char, ..chars] []]

--| The lines `Text.linesFrom` gives have at most the characters of the
--| finished lines, the current line and the characters left, in all.
--|
--| Proof idea: induction on the characters left; a line feed moves the
--| current line, at most as long once ended ([`Text.lengthEndLine`]), to the
--| finished lines, and any other character moves to the current line.
theorem Text.sumLengthLinesFrom ∀ (chars line: List Char) (acc: List Text):
    (Text.linesFrom line acc chars).sumBy Text.length ≤ acc.sumBy Text.length + line.length + chars.length :=
  match chars with
    | [] =>
      match line with
        | [] => arithmetic [List.sumByReverseOnto acc [] Text.length]
        | [c, ..cs] =>
          let last := MkText (List.reverseOnto [c, ..cs] [])
          arithmetic [
            List.sumByReverseOnto [last, ..acc] [] Text.length,
            List.sumByCons acc last Text.length,
            List.lengthReverseOnto [c, ..cs] []
          ]
    | [char, ..rest] =>
      match feed: Char.isLineFeedCode (Char.toNat char) with
        | True =>
          arithmetic [
            Text.sumLengthLinesFrom rest [] [Text.endLine line, ..acc],
            List.sumByCons acc (Text.endLine line) Text.length,
            Text.lengthEndLine line
          ]
        | False => arithmetic [Text.sumLengthLinesFrom rest [char, ..line] acc]

--| A text's lines have at most its characters in all: the line endings are
--| dropped.
theorem Text.sumLengthLines ∀ (text: Text): text.lines.sumBy Text.length ≤ text.length :=
  Text.sumLengthLinesFrom (Text.toList text) [] []

--| Dropping whitespace never adds characters.
theorem Text.lengthDropSpaces ∀ (chars: List Char): (Text.dropSpaces chars).length ≤ chars.length := match chars with
  | [] => byComputing
  | [char, ..rest] =>
    match space: Char.isWhitespace char with
      | True => arithmetic [Text.lengthDropSpaces rest]
      | False => arithmetic

--| A text written `count` times over is `count` times as long.
theorem Text.lengthRepeat ∀ (text: Text) (count: Nat): (text.repeat count).length = count * text.length :=
  List.lengthConcatReplicate text.toList count

--| Trimming never adds characters: `text.trim.chars` is at most as long as
--| `text`.
theorem Text.lengthTrim ∀ (text: Text): text.trim.length ≤ text.length :=
  let first := Text.lengthDropSpaces (Text.toList text)
  let reversed := List.lengthReverseOnto (Text.dropSpaces (Text.toList text)) []
  let second := Text.lengthDropSpaces (List.reverseOnto (Text.dropSpaces (Text.toList text)) [])
  let last := List.lengthReverseOnto (Text.dropSpaces (List.reverseOnto (Text.dropSpaces (Text.toList text)) [])) []
  arithmetic
