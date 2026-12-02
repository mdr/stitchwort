--| How many pieces text functions make, as the sizes of their results
--| (docs/proposals/aoc-2026-bounds.md): a text has at most one line more
--| than it has characters, and trimming never adds characters. These give
--| the sizes a time bound in the input's length needs for what comes after
--| `lines` or `trim`.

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

--| Dropping whitespace never adds characters.
theorem Text.lengthDropSpaces ∀ (chars: List Char): (Text.dropSpaces chars).length ≤ chars.length := match chars with
  | [] => byComputing
  | [char, ..rest] =>
    match space: Char.isWhitespace char with
      | True => arithmetic [Text.lengthDropSpaces rest]
      | False => arithmetic

--| Trimming never adds characters: `text.trim.chars` is at most as long as
--| `text`.
theorem Text.lengthTrim ∀ (text: Text): text.trim.length ≤ text.length :=
  let first := Text.lengthDropSpaces (Text.toList text)
  let reversed := List.lengthReverseOnto (Text.dropSpaces (Text.toList text)) []
  let second := Text.lengthDropSpaces (List.reverseOnto (Text.dropSpaces (Text.toList text)) [])
  let last := List.lengthReverseOnto (Text.dropSpaces (List.reverseOnto (Text.dropSpaces (Text.toList text)) [])) []
  arithmetic [first, reversed, second, last]
