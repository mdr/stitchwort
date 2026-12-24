-- Tests of the text round trip's two conditions, `Json.depth` and
-- `Json.keysApart`, against the reader they describe, and of strings.

--| Whether the reader reads back the value's text.
def Json.Tests.textBack (json: Json): Bool := Json.parse json.toText == Ok json

--| `depth` arrays, one inside the next, round an empty object or `null`.
def Json.Tests.nest: (depth: Nat) → Json
  | 0 => JNull
  | 1 => JObject []
  | Succ depth => JList [Json.Tests.nest depth]

test "Json.depth: what is not an array or object is 0 deep, an empty one 1" :=
  [JNull, Json.nat 3, JText "[[", JList [], JObject [], JList [JList [Json.nat 1]]].map Json.depth == [0, 0, 0, 1, 1, 2]

test "Json.depth: the deepest item or value counts" :=
  Json.depth (JObject [("a", JList []), ("b", JList [JObject [("c", JList [JNull])]]), ("d", JNull)]) == 4

test "Json.depth: the reader takes a text as deep as Json.maxDepth, and none deeper" :=
  [128, 129].map (depth => (Json.depth (Json.Tests.nest depth), Json.Tests.textBack (Json.Tests.nest depth)))
    == [(128, True), (129, False)]

test "Json.keysApart: an object with a key twice, at any depth, is not read back" :=
  let twice := JObject [("a", JNull), ("b", JBool True), ("a", JNull)]
  let values :=
    [JObject [("a", JNull), ("b", JObject [("a", JNull)])], twice, JList [JNull, twice], JObject [("a", JList [twice])]]
  values.map (json => (Json.keysApart json, Json.Tests.textBack json))
    == [(True, True), (False, False), (False, False), (False, False)]

test "Json.Reader.stringQuoted: strings with escapes, control characters and characters outside the BMP" :=
  let texts := ["", "a\"b\\c/d", "\u{0}\u{8}\t\n\u{b}\u{c}\r\u{1f} \u{7f}",
    "é\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{1f600}\u{10ffff}"]
  texts.all (text => Json.Tests.textBack (JText text))
