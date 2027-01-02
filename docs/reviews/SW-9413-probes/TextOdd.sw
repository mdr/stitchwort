-- Text functions on odd characters: each line must be the same on all runners.
import Std (IO, List, Nat, Text)

def odd: List Text := ["", "a\u{A0}", "a\u{2003}", "a\u{3000}", "a\u{FEFF}", "a\u{85}", "a\u{2028}", "a\u{200B}",
  "a\u{1680}", "a\u{180E}", "a\u{B}\u{C}", "\u{1F600}x\u{1F600}", "\u{DF}\u{130}\u{1C5}", "\u{FB01}",
  "\u{3A3}\u{3C3}\u{3C2}", "x\u{301}", "\u{10FFFF}\u{FFFF}\u{E000}"]

def show (texts: List Text): Text := "${texts.map (text => text.toList.map .toNat)}"

def main(): {IO} () :=
  IO.print (show (odd.map .trimEnd))
  IO.print (show (odd.map .trim))
  IO.print (show (odd.map .toAsciiUpper))
  IO.print (show (odd.map .toAsciiLower))
  IO.print "${odd.map .toList}"
  IO.print (show ("a\u{1F600}b\u{1F601}c\u{1F600}".splitList '\u{1F600}'))
  IO.print (show [("\u{1F600}\u{1F601}\u{1F600}".replace "\u{1F600}" "\u{1F601}\u{1F601}")])
  IO.print "${odd.sort.map .length} ${odd}"
  IO.print (show odd.sort)
  IO.print (show ("a\r\nb\rc\n\n".lines))
  IO.print (show ("a  b\t\u{A0}c \n".words))
  IO.print "${"007".toNat} ${"+7".toNat}"
