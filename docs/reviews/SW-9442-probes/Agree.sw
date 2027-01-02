--| Odd texts, numbers and orders, to compare the ways of running.
import Std (Int, IO, List, Map, Nat, Set, Text)

def names: List Text := ["\u{10000}", "\u{ffff}", "\u{ff5e}", "é", "e\u{301}", "", " ", "\u{a0}", "\u{200b}",
  "\u{feff}", "Z", "z", "_", "ß", "İ", "ſ", "\u{0}", "\r", "ŉ"]

def report: List Text := [
  "${Set.fromList names}",
  "${names.map .length}",
  "${names.map .trim}",
  "${names.map .isEmpty}",
  "${names.map .toAsciiUpper}",
  "${names.map .toAsciiLower}",
  "${names.groupBy .length}",
  "${"a\r\nb\rc\n\nd\u{2028}e\n".lines}",
  "${" a\u{a0}b\u{3000}c\u{200b}d\te\u{85}f ".words}",
  "${"a:b::c:".split ':'}",
  "${":".split ':'}",
  "${"".split ':'}",
  "${"".lines}",
  "${["12", "012", "", "-0", "+1", "1 ", "１２", "99999999999999999999999", "0x1"].map .toNat}",
  "${["12", "-012", "-0", "", "-", "+1", "- 1", "−1"].map .toInt}",
  "${(2.pow 64 - 1, 2.pow 64 + 1, 2.pow 53 + 1, 2.pow 128 / 3, 2.pow 128 % 1000007)}",
  "${(7 / 0, 7 % 0, 3 - 5, 0.pow 0)}",
  "${["b", "a", "\u{10000}", "\u{ffff}"].sort}",
  "${"é𝒳e\u{301}".reverse}",
  "${Map.fromList [("a", 1), ("b", 2), ("a", 3)]}",
  "${["x"].joinWith ", "}|${([]: List Text).joinWith ", "}"
]

def main (): {IO} () := report.forEach IO.print
