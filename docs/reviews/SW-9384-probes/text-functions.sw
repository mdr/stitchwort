-- Many text functions on odd texts: run it with `run`, `run --js`,
-- `run --machine` and `run --reference`, and compare the outputs.
namespace Probe

import Std (Char, IO, List, Path, Text)

def odd: List Text := ["", " ", "\n", "\r", "\r\n", "a\r\nb", "a\rb\n", "a\n\n", "\n\na", "\u{feff}a",
  "a\u{a0}b\u{3000}c", "\u{85}x\u{2028}y", "\u{b}\u{c}\u{1c}\u{1d}\u{1e}\u{1f}z", "\u{0}\u{7f}", "\u{1f600}",
  "\u{1f600}\u{1f601}a", "e\u{301}", "\u{d7ff}\u{e000}\u{ffff}\u{10ffff}", "\u{1f468}\u{200d}\u{1f469}", "ß", "İıſKÅ",
  "ǅ", "Σς", "aaa", "aXbXc", "007", "-0", "+5", "1_000", " 42", "٣", "99999999999999999999", "-", "--1", "$&", "$1$$",
  "a.b*c", "\\n", "\"q\"", "\u{180e}x\u{200b}", "\u{2007}7\u{202f}"]

def seps: List Text := ["", "a", "X", "\n", "\r\n", "\u{1f600}", "aa", "$&", ".", "\u{301}"]

def one (t: Text): {IO} () :=
  IO.print "== ${[t]} ${t.length} ${t.utf8Length} ${t.toList.map .toNat}"
  IO.print "${t.lines} ${t.words} ${[t.trim, t.trimStart, t.trimEnd, t.reverse, t.foldCase]}"
  IO.print "${[t.toAsciiUpper, t.toAsciiLower]} ${t.toNat} ${t.toInt} ${t.uncons} ${t.isEmpty}"
  IO.print
    "${[t.take 1, t.drop 1, t.slice 1 2, t.padLeft 3 '*', t.padRight 3 '\u{1f600}', t.everyNth 2, t.repeat 2]} ${t.get 1}"
  IO.print
    "${t.chunksOf 2} ${t.toList.map .isWhitespace} ${t.toList.map .digitValue} ${t.toPath.show} ${t.toPath.extension}"
  seps.forEach (s =>
    IO.print
      "${(t.splitOn s).toList} ${t.splitOnce s} ${t.replace s "$&<"} ${t.contains s} ${t.startsWith s} ${t.endsWith s} ${t.stripPrefix s} ${t.stripSuffix s} ${(t < s: Bool)} ${t == s} ${t.foldCase == s}")
  IO.print "${(t.split 'a').toList} ${t.splitList '\n'}"

def main(): {IO} () :=
  odd.forEach one
  IO.print "${odd.sort}"
  IO.print "${odd.toSet.toList == odd.sort.dedupAdjacent}"
  IO.print "${[Text.concat odd, odd.joinWith "\u{1f600}", Text.join odd '\r'].map .length}"
