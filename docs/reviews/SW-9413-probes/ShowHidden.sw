-- `Show.toSource` and `${[…]}` against the display of a failed test.
def hidden: List Text := ["a\r", "a\u{0}", "a\u{85}", "a\u{200B}", "\u{FEFF}a", "a\u{A0}"]

test "toSource writes what the test display writes" :=
  hidden.map Show.toSource
    == ["\"a\\r\"", "\"a\\u{0}\"", "\"a\\u{85}\"", "\"a\\u{200B}\"", "\"\\u{FEFF}a\"", "\"a\\u{A0}\""]
