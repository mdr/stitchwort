-- Tests of `Bytes` (Bytes/Bytes.sw), in a file of their own: they call
-- methods on the bytes of text literals (`"a".utf8.take 3`), receivers whose
-- type the loader does not read, so in Bytes.sw they named `Text`'s `take`,
-- `drop` and `endsWith` and loaded Text/Text.sw for every program that
-- loads `Bytes`. That is most programs: `Bytes` is a type of the core, so
-- any `x.length` on a receiver of unknown type names Bytes.sw.

test "Bytes.dropWhile and dropEndWhile" :=
  "  a b ".utf8.dropWhile (byte => byte.value == 32) == "a b ".utf8
    ∧ "  a b ".utf8.dropEndWhile (byte => byte.value == 32) == "  a b".utf8
    ∧ "   ".utf8.dropEndWhile (byte => byte.value == 32) == Bytes.empty
    ∧ Bytes.empty.dropEndWhile (byte => byte.value == 32) == Bytes.empty
test "Bytes.endsWith" :=
  "line\r\n".utf8.endsWith "\r\n".utf8
    ∧ "line".utf8.endsWith Bytes.empty
    ∧ !("line".utf8.endsWith "\r\n".utf8)
    ∧ !("n".utf8.endsWith "\r\n".utf8)
test "Bytes.contains" :=
  "a=1; b=2".utf8.contains "; ".utf8
    ∧ !("a=1".utf8.contains ";".utf8)
    ∧ "a".utf8.contains Bytes.empty
    ∧ Bytes.empty.contains Bytes.empty
test "Bytes.map and foldLeft" :=
  "abc".utf8.map (byte => Byte.wrap (byte.value + 1)) == "bcd".utf8
    ∧ "abc".utf8.foldLeft 0 (sum byte => sum + byte.value) == 294

test "Bytes.toTextLossy: the Unicode Standard's tables 3-8 to 3-11" :=
  (Bytes.fromNats [192, 175, 224, 128, 191, 240, 129, 130, 65]).toTextLossy
    == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
    ∧ (Bytes.fromNats [237, 160, 128, 237, 191, 191, 237, 175, 65]).toTextLossy
      == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
    ∧ (Bytes.fromNats [244, 145, 146, 147, 255, 65, 128, 191, 66]).toTextLossy
      == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A\u{FFFD}\u{FFFD}B"
    ∧ (Bytes.fromNats [225, 128, 226, 240, 145, 146, 241, 191, 65]).toTextLossy == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
test "Bytes.toTextLossy: well-formed bytes, and a character cut short at the end" :=
  "h\u{E9}\u{20AC}\u{1D11E}".utf8.toTextLossy == "h\u{E9}\u{20AC}\u{1D11E}"
    ∧ ("a\u{20AC}".utf8.take 3).toTextLossy == "a\u{FFFD}"
    ∧ (Bytes.fromNats [72, 101, 108, 108, 111, 32, 240, 144, 128, 87]).toTextLossy == "Hello \u{FFFD}W"
    ∧ Bytes.empty.toTextLossy == ""
