namespace Probe

import Std (Char, List, Text)

def t: Text := "a\r\n\u{1f600}\r<&\"é\u{2028}\u{0}\n"

def facts: (List Text, List Text, Nat, Nat, Text, Option Text) :=
  (t.lines, t.words, t.length, t.utf8Length, t.reverse, t.stripPrefix "a\r")
