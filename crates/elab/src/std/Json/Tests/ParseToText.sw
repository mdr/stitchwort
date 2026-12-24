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

--| Whether no run of digits in the value's text is over the reader's limit.
def Json.Tests.digitsWithin (json: Json): Bool := Json.digitsWithin Json.maxDigits json

--| The number written as `count` nines.
def Json.Tests.nines (count: Nat): Nat := 10.pow count - 1

test "Json.Reader.numberWritten: numbers of either sign, with and without an exponent" :=
  let numbers: List Json.Number := [
    { digits = 0, exponent = 0 },
    { digits = 0, exponent = 7 },
    { digits = 1200, exponent = 0 },
    { digits = -5, exponent = 3 },
    { digits = 125, exponent = -1 },
    { digits = -9007199254740991, exponent = -10 }
  ]
  numbers.map (.toText) == ["0", "0e7", "1200", "-5e3", "125e-1", "-9007199254740991e-10"]
    ∧ numbers.all (number => Json.Tests.digitsWithin (JNumber number) ∧ Json.Tests.textBack (JNumber number))

test "Json.digitsWithin: 1,000 digits are read back, 1,001 are not, in the digits or the exponent" :=
  let numbers: List Json.Number := [
    { digits = (Json.Tests.nines 1000).toInt, exponent = 0 },
    { digits = (Json.Tests.nines 1001).toInt, exponent = 0 },
    { digits = -(Json.Tests.nines 1001).toInt, exponent = 0 },
    { digits = 1, exponent = -(Json.Tests.nines 1000).toInt },
    { digits = 1, exponent = (10.pow 1000).toInt }
  ]
  numbers.map (number => (Json.Tests.digitsWithin (JNumber number), Json.Tests.textBack (JNumber number)))
    == [(True, True), (False, False), (False, False), (True, True), (False, False)]

test "Json.digitsWithin: a number the reader gives may be one whose text it refuses" :=
  -- 1,000 digits, a point and one more: each run is within the limit, but
  -- the number has 1,001 digits, and the printer writes them in one run.
  let longer := "${Json.Tests.nines 1000}.9"
  -- An exponent of 1,000 digits, less one place for the fraction, has 1,001.
  let smaller := "1.5e-${Json.Tests.nines 1000}"
  [longer, smaller].map (text =>
    (Json.parse text).map (json => (Json.Tests.digitsWithin json, Json.Tests.textBack json)))
    == [Ok (False, False), Ok (False, False)]

test "Json.digitsWithin: holds of the bounded numbers a codec writes, at any depth" :=
  Json.Tests.digitsWithin (Json.encode (9007199254740991: SafeNat))
    ∧ Json.Tests.digitsWithin (Json.encode (-9007199254740991: SafeInt))
    ∧ Json.Tests.digitsWithin (JObject [("a", JList [Json.nat 3, JText "9"]), ("b", JNull)])
    ∧ !(Json.Tests.digitsWithin (JObject [("a", JList [Json.nat (Json.Tests.nines 1001)])]))
