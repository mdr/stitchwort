import Json.Step (AtKey, AtIndex, AtEntry)
import Json.Error (Malformed, Mismatch)
import Json.Whole (Whole, Fraction, TooBig)

--| `Json`: JSON values (RFC 8259), their text, and conversion to and from a
--| program's own types.
--|
--|   Json.parse "{\"grams\":1000}"                     -- text to a `Json`, or where it stops being JSON
--|   json.toText                                       -- a `Json` to text, on one line
--|   let booking: Result Booking Json.Error := Json.decode json
--|   Json.encode booking                               -- a `Json`
--|   Json.decodeText text, Json.encodeText booking     -- both steps at once
--|
--| `Json.encode` and `Json.decode` work for a type with a `Json.Codec`
--| instance, which holds the type's description (`Described`): text,
--| booleans, `SafeNat`, `SafeInt`, lists, options, maps with text or number keys, `Json`
--| itself, and a program's own types where it gives them an instance (see
--| `Json.Codec`). A plain `Nat` or `Int` has none, because a reader that
--| keeps numbers as 64-bit floats rounds one above 2^53 − 1 without an
--| error: a field is a `SafeNat`, or says how it is written with
--| [`Json.digits`] or [`Json.text`].
--|
--| What the text reader refuses, though RFC 8259 lets a parser take it or
--| says its behaviour is unpredictable:
--|
--| - an object with the same key twice (§4: names "SHOULD be unique", and
--|   readers disagree on which entry wins; I-JSON, RFC 7493 §2.3, forbids it);
--| - an escaped surrogate with no partner, such as `"\uDEAD"` (§8.2; RFC
--|   7493 §2.1 forbids it): a `Text` holds only Unicode scalar values;
--| - a byte order mark at the start (§8.1 lets a parser ignore one);
--| - arrays and objects nested more than [`Json.maxDepth`] deep (§9 lets a
--|   parser set a limit).
--|
--| It has no limit on a text's size or a string's length.

--| A JSON number, kept as written and never as a float: the whole number
--| `digits` times ten to the `exponent`. `1200` is `{ digits = 1200,
--| exponent = 0 }`, `12.5` is `{ digits = 125, exponent = -1 }`, and `1e400`
--| is `{ digits = 1, exponent = 400 }`: reading one never builds a big power.
--| Two numbers are equal only when written with the same digits and
--| exponent: `1.0` is not `1`. `-0` is 0.
type Json.Number = { digits: Int, exponent: Int }

--| A JSON value. An object keeps its entries in the order written.
type Json =
  | JNull
  | JBool (bool: Bool)
  | JNumber (number: Json.Number)
  | JText (text: Text)
  | JList (items: List Json)
  | JObject (fields: List (Text, Json))

--| One step into a JSON value: an object's entry, under a field's name that
--| the type knows (`AtKey`), a list's item, or the entry of an object that
--| is read as a map, whose key is the JSON's own (`AtEntry`).
type Json.Step =
  | AtKey (name: Text)
  | AtIndex (index: Nat)
  | AtEntry (key: Text)

--| Why JSON couldn't be read. `Malformed`: the text isn't JSON (or is
--| something this reader refuses) at this line and column, both counted
--| from 1, in characters. `Mismatch`: the JSON isn't what a type needs;
--| `path` leads from the outside in to the value that is wrong.
--| [`Json.Error.message`] says it in words, and [`Json.Error.shown`] with
--| nothing of the JSON in them.
type Json.Error =
  | Malformed (line: Nat) (column: Nat) (problem: Described.Reason)
  | Mismatch (path: List Json.Step) (problem: Described.Reason)

--| The whole number as JSON.
def Json.int (number: Int): Json := JNumber { digits = number, exponent = 0 }

--| The whole number as JSON.
def Json.nat (number: Nat): Json := Json.int number.toInt

--| The most decimals a number is written with ([`Json.Number.toText`]). 18
--| is the most that amounts in use have (the smallest unit of the currency
--| ether is 1e-18), and a bound there must be: `1e-1000000000` is a
--| number too, and with its zeros written out it would be a gigabyte.
def Json.Number.mostDecimals: Nat := 18

--| Whether the number is written with a point: it has decimals, and no
--| more than [`Json.Number.mostDecimals`].
def Json.Number.hasPoint (number: Json.Number): Bool := match number.exponent with
  | NegSucc before => before < Json.Number.mostDecimals
  | OfNat _ => False

--| `size` with a point before its last `places` digits, a 0 in front of
--| the point where there are no others, and `rest` after it all.
def Json.Number.pointedOnto (rest: List Char) (size: Nat): (places: Nat) → List Char
  | 0 => (Nat.toText size).toList ++ ['.', ..rest]
  | Succ places => Json.Number.pointedOnto [Nat.digitChar (size % 10), ..rest] (size / 10) places

--| The number as JSON text: `1200`, `-5`, `12.5`. Decimals are all
--| written, up to 18 of them ([`Json.Number.mostDecimals`]), zeros at the
--| end too: 1250 thousandths, `{ digits = 1250, exponent = -3 }`, is
--| `1.250`, which reads back as those thousandths, where `1.25` would read
--| back as 125 hundredths. With more decimals than that, and with zeros to
--| be added at the end, the number keeps its exponent: `1e-19`, `12e2`.
def Json.Number.toText (number: Json.Number): Text :=
  if number.hasPoint then
    let size := Json.Number.pointedOnto [] number.digits.natAbs number.exponent.natAbs
    Text.fromList (if number.digits.isNeg then ['-', ..size] else size)
  else if number.exponent == 0 then number.digits.toText
  else "${number.digits}e${number.exponent}"

--| The number as a person would write it, for error messages: `1200.5`
--| as [`Json.Number.toText`] writes it, and `1200` where that writes `12e2`
--| (`0` where it writes `0e2`).
--| A number with an exponent beyond ±20 keeps its exponent (`1e400`).
def Json.Number.plain (number: Json.Number): Text :=
  let places := number.exponent.natAbs
  if number.exponent == 0 ∨ places > 20 then number.toText
  else
    let sign := if number.digits < 0 then "-" else ""
    let digits := number.digits.natAbs.toText
    if number.exponent > 0 then if number.digits == 0 then "0" else sign ++ digits ++ "0".repeat places
    else
      let padded := digits.padLeft (places + 1) '0'
      let whole := padded.length - places
      "${sign}${padded.take whole}.${padded.drop whole}"

--| What [`Json.Number.whole`] finds.
type Json.Whole = | Whole (number: Int) | Fraction | TooBig

--| The number as a whole number within ±(2^53 − 1): `Fraction` if it isn't
--| whole (`1200.5`), `TooBig` if it is outside the bounds. `1200.0` and
--| `1.2e3` are the whole number 1200. Decided from the count of digits and
--| the exponent before anything is computed, so `1e1000000000` costs nothing.
def Json.Number.whole (number: Json.Number): Json.Whole :=
  let size := number.digits.natAbs
  let count := size.toText.length
  if size == 0 then Whole 0
  else
    match number.exponent with
      | OfNat zeros =>
        if count + zeros > 16 then TooBig else Json.Whole.bounded number.digits.isNeg (size * 10.pow zeros)
      | NegSucc before =>
        let places := before + 1
        if places ≥ count then Fraction
        else
          -- Whole if the last `places` digits are zeros, and then the
          -- digits before them: asked of the digits' text, since ten to
          -- the `places` costs the square of `places` to work out, and a
          -- stranger chooses how long a fraction is.
          let MkPair front back := size.toText.toList.splitAt (count - places)
          if back.all (== '0') then Json.Whole.bounded number.digits.isNeg ((Text.fromList front).toNat.getOrElse 0)
          else Fraction

--| The whole number of this sign and size, if it is within the bounds.
def Json.Whole.bounded (negative: Bool) (size: Nat): Json.Whole :=
  if size > 9007199254740991 then TooBig
  else if negative then Whole size.toInt.neg
  else Whole size.toInt

--| The entry of an object with this key (the first, if a hand-built object
--| has it twice); `None` if there is none or the value isn't an object.
def Json.field (json: Json) (key: Text): Option Json := match json with
  | JObject fields => fields.lookup key
  | _ => None

-- Writing

--| The hexadecimal digit for a number below 16, in lower case.
def Json.hexDigit (value: Nat): Char := ("0123456789abcdef".toList.get value).getOrElse '0'

--| One character of a string as JSON writes it, in front of `rest`. RFC 8259
--| §7: a quotation mark, a backslash and the control characters U+0000 to
--| U+001F must be escaped; everything else is written as it is.
def Json.escapeOnto (char: Char) (rest: List Char): List Char := match char.toNat with
  | 34 => ['\\', '"', ..rest]
  | 92 => ['\\', '\\', ..rest]
  | 8 => ['\\', 'b', ..rest]
  | 9 => ['\\', 't', ..rest]
  | 10 => ['\\', 'n', ..rest]
  | 12 => ['\\', 'f', ..rest]
  | 13 => ['\\', 'r', ..rest]
  | code =>
    if code < 32 then ['\\', 'u', '0', '0', Json.hexDigit (code / 16), Json.hexDigit (code % 16), ..rest]
    else [char, ..rest]

--| The characters of a string, escaped, and its closing quote, in front of `rest`.
@[allow "fold"] -- the proofs go down the list with it
def Json.quoteOnto (rest: List Char): (chars: List Char) → List Char
  | [] => ['"', ..rest]
  | [char, ..chars] => Json.escapeOnto char (Json.quoteOnto rest chars)

--| The text as a JSON string, in quotes: `Json.quote "a\"b"` is `"a\"b"`
--| with its quotes and backslash.
def Json.quote (text: Text): Text := Text.fromList ['"', ..Json.quoteOnto [] text.toList]

--| The value's text in front of `rest`.
@[noReceiver]
def Json.writeOnto (rest: List Char): (json: Json) → List Char
  | JNull => "null".toList ++ rest
  | JBool True => "true".toList ++ rest
  | JBool False => "false".toList ++ rest
  | JNumber number => number.toText.toList ++ rest
  | JText text => ['"', ..Json.quoteOnto rest text.toList]
  | JList [] => ['[', ']', ..rest]
  | JList [item, ..items] => ['[', ..Json.writeOnto (Json.writeItemsOnto rest items) item]
  | JObject [] => ['{', '}', ..rest]
  | JObject [(key, value), ..fields] =>
    ['{', '"', ..Json.quoteOnto [':', ..Json.writeOnto (Json.writeFieldsOnto rest fields) value] key.toList]

--| The rest of a list after its first item, with the closing bracket.
def Json.writeItemsOnto (rest: List Char): (items: List Json) → List Char
  | [] => [']', ..rest]
  | [item, ..items] => [',', ..Json.writeOnto (Json.writeItemsOnto rest items) item]

--| The rest of an object after its first entry, with the closing brace.
def Json.writeFieldsOnto (rest: List Char): (fields: List (Text, Json)) → List Char
  | [] => ['}', ..rest]
  | [(key, value), ..fields] =>
    [',', '"', ..Json.quoteOnto [':', ..Json.writeOnto (Json.writeFieldsOnto rest fields) value] key.toList]

--| The value as JSON text, on one line with no spaces:
--| `{"postcode":"IV27 4AA","grams":1000}`. Strings are escaped as RFC 8259
--| §7 requires and no further, so characters outside ASCII are written as
--| they are. [`Json.parse`] reads it back to the same value
--| ([`Json.parseToText`]), unless an object has a key twice or the value
--| nests more than [`Json.maxDepth`] deep.
def Json.toText (json: Json): Text := Text.fromList (Json.writeOnto [] json)

--| The start of the value's text ([`Json.toText`]), written from the
--| front so that a large value costs no more than a small one: all of the
--| text if it has at most `most` characters, and otherwise at least `most`
--| characters of which the first `most` are the text's. A number is
--| written whole.
@[noReceiver]
def Json.start (most: Nat) (json: Json): List Char :=
  if most == 0 then []
  else
    match json with
      | JText text => ['"', ..Json.quoteOnto [] (text.toList.take most)]
      | JList [] => ['[', ']']
      | JList [item, ..items] =>
        let first := Json.start (most - 1) item
        ['[', ..first ++ Json.startItems (most - 1 - first.length) items]
      | JObject [] => ['{', '}']
      | JObject [(key, value), ..fields] =>
        let first := Json.startField (most - 1) key value
        ['{', ..first ++ Json.startFields (most - 1 - first.length) fields]
      | other => Json.writeOnto [] other

--| The start of an entry's text, `"key":value`, as [`Json.start`] gives a value's.
@[noReceiver]
def Json.startField (most: Nat) (key: Text) (value: Json): List Char :=
  let name := ['"', ..Json.quoteOnto [':'] (key.toList.take most)]
  name ++ Json.start (most - name.length) value

--| The start of a list's text after its first item, closing bracket
--| included, as [`Json.start`] gives a value's.
@[noReceiver]
def Json.startItems (most: Nat): (items: List Json) → List Char
  | [] => [']']
  | [item, ..items] =>
    if most == 0 then []
    else
      let next := [',', ..Json.start (most - 1) item]
      next ++ Json.startItems (most - next.length) items

--| The start of an object's text after its first entry, closing brace
--| included, as [`Json.start`] gives a value's.
@[noReceiver]
def Json.startFields (most: Nat): (fields: List (Text, Json)) → List Char
  | [] => ['}']
  | [(key, value), ..fields] =>
    if most == 0 then []
    else
      let next := [',', ..Json.startField (most - 1) key value]
      next ++ Json.startFields (most - next.length) fields

--| The value's text, cut short with `…` if it is long: for error messages.
--| Only the start of the value is written out ([`Json.start`]), so a
--| megabyte of JSON in the wrong place costs what forty characters do. A
--| number is written plainly ([`Json.Number.plain`]), near enough as it
--| was sent.
def Json.brief (json: Json): Text := match json with
  | JNumber number => number.plain
  | _ =>
    let start := Json.start 41 json
    if start.length > 40 then Text.fromList (start.take 40) ++ "…" else Text.fromList start

-- Errors

--| The path as text: `parcel.weight`, `items[2].name`; empty for the
--| outermost value.
def Json.Step.pathText: (path: List Json.Step) → Text
  | [] => ""
  | [AtKey name, ..rest] => name ++ Json.Step.restText rest
  | [AtIndex index, ..rest] => "[${index}]" ++ Json.Step.restText rest
  | [AtEntry key, ..rest] => key ++ Json.Step.restText rest

--| The steps after the first, each key with its dot.
def Json.Step.restText: (path: List Json.Step) → Text
  | [] => ""
  | [AtKey name, ..rest] => "." ++ name ++ Json.Step.restText rest
  | [AtIndex index, ..rest] => "[${index}]" ++ Json.Step.restText rest
  | [AtEntry key, ..rest] => "." ++ key ++ Json.Step.restText rest

--| The error for a reader: `line 1, column 9: expected ':', found '1'`,
--| `parcel.weight: expected a whole number, found "ten"`; with no path, for
--| the outermost value, the problem alone. A character in it that changes
--| the direction of text is written as its escape ([`Text.showingDirection`]).
def Json.Error.message (error: Json.Error): Text :=
  let said := match error with
    | Malformed line column problem => "line ${line}, column ${column}: ${problem.full}"
    | Mismatch [] problem => problem.full
    | Mismatch path problem => "${Json.Step.pathText path}: ${problem.full}"
  -- A problem quotes the text that was read (a key, a value's start), which
  -- may be a stranger's.
  said.showingDirection

--| The error for a log: [`Json.Error.message`] with everything that was in
--| the JSON written `***`, `owner: expected an object, found "***"`. The
--| type's own names stay: the fields on the way, a missing field, the words
--| it takes. A map's key is the JSON's own, so it is `***` too, and so are
--| the words of a type's own check, which may quote what it was given
--| ([`Described.Reason`]).
def Json.Error.shown (error: Json.Error): Text :=
  let said := match error with
    | Malformed line column problem => "line ${line}, column ${column}: ${problem.shown}"
    | Mismatch [] problem => problem.shown
    | Mismatch path problem =>
      let known := path.map (match
        | AtEntry _ => AtEntry "***"
        | step => step)
      "${Json.Step.pathText known}: ${problem.shown}"
  said.showingDirection

--| The same error one step further in: a `Mismatch` found inside the value
--| at `step`.
def Json.Error.under (error: Json.Error) (step: Json.Step): Json.Error := match error with
  | Mismatch path problem => Mismatch [step, ..path] problem
  | other => other

--| A refusal by a codec by hand, at the value it reads, in words that a log
--| shows as they are. So `words` must quote nothing of the JSON:
--| `Json.Error.own "a refund needs a charge or a payment"`.
def Json.Error.own (words: Text): Json.Error := Mismatch [] (Described.Reason.own words)

--| A refusal by a codec by hand in words that quote what it read: `say` is
--| given `read` for [`Json.Error.message`], and `***` for
--| [`Json.Error.shown`], which a log has. All else in the words is shown:
--| `Json.Error.quoting code (code => "no currency has the code ${code}")`.
def Json.Error.quoting (read: Text) (say: Text → Text): Json.Error := Mismatch [] (Described.Reason.quoting read say)

--| A refusal by a codec by hand in words that a log doesn't show, since they
--| may quote the JSON: what [`Json.Codec.via`] makes of its `Text`.
def Json.Error.hidden (words: Text): Json.Error := Mismatch [] (Described.Reason.hidden words)

test "Json: a value's text" :=
  (JObject [
    ("postcode", JText "IV27 4AA"),
    ("grams", Json.nat 1000),
    ("tags", JList [JBool True, JNull, JList [], JObject []])
  ]).toText
    == "{\"postcode\":\"IV27 4AA\",\"grams\":1000,\"tags\":[true,null,[],{}]}"

test "Json: numbers are written as kept" :=
  [Json.int (-5), JNumber { digits = 125, exponent = -1 }, JNumber { digits = 1, exponent = 400 }].map .toText
    == ["-5", "12.5", "1e400"]

--| Numbers with decimals, and with exponents either side of what is
--| written out.
def Json.Tests.decimals: List Json :=
  [(1250, -3), (125, -2), (5, -3), (-1250, -3), (-5, -1), (0, -2), (1, -18), (1, -19), (-1, -1000000000), (12, 2)].map
    ((digits, exponent) => JNumber { digits, exponent })

test "Json: a number with decimals is written with a point, up to 18 of them" :=
  Json.Tests.decimals.map .toText
    == ["1.250", "1.25", "0.005", "-1.250", "-0.5", "0.00", "0.000000000000000001", "1e-19", "-1e-1000000000", "12e2"]

test "Json: a number in a message is written plainly" :=
  [(12005, -1), (12, 2), (-5, -3), (5, 0), (0, -2), (1, 400), (1, -21), (0, 5)].map ((digits, exponent) =>
    (JNumber { digits, exponent }).brief)
    == ["1200.5", "1200", "-0.005", "5", "0.00", "1e400", "1e-21", "0"]

test "Json: a string's quote, backslash and control characters are escaped, and nothing else" :=
  Json.quote "a\"b\\c\n\t\u{8}\u{c}\r\u{1}\u{1f}/é\u{1F600}\u{7f}"
    == "\"a\\\"b\\\\c\\n\\t\\b\\f\\r\\u0001\\u001f/é\u{1F600}\u{7f}\""

test "Json: whole numbers, from the digits and the exponent" :=
  [
        { digits = 1200, exponent = 0 },
        { digits = 12000, exponent = -1 },
        { digits = 12, exponent = 2 },
        { digits = 12005, exponent = -1 },
        { digits = 0, exponent = -1000000000 },
        { digits = 1, exponent = 1000000000 },
        { digits = 1, exponent = -1000000000 },
        { digits = 9007199254740991, exponent = 0 },
        { digits = 9007199254740992, exponent = 0 },
        { digits = -9007199254740991, exponent = 0 }
      ].map Json.Number.whole
    == [
      Whole 1200,
      Whole 1200,
      Whole 1200,
      Fraction,
      Whole 0,
      TooBig,
      Fraction,
      Whole 9007199254740991,
      TooBig,
      Whole (-9007199254740991)
    ]

test "Json: an error's path" :=
  [
        Mismatch [AtKey "parcel", AtKey "weight"] (Described.Reason.own "expected a whole number"),
        Mismatch [AtKey "items", AtIndex 2, AtKey "name"] (Described.Reason.own "expected text"),
        Mismatch [AtIndex 0] (Described.Reason.own "expected text"),
        Mismatch [] (Described.Reason.own "expected an object"),
        Malformed 1 9 (Described.Reason.own "expected ':'")
      ].map .message
    == ["parcel.weight: expected a whole number", "items[2].name: expected text", "[0]: expected text",
      "expected an object", "line 1, column 9: expected ':'"]

--| What [`Json.brief`] must equal: the whole text written out, then cut.
def Json.Tests.briefWhole (json: Json): Text :=
  let text := json.toText
  if text.length > 40 then text.take 40 ++ "…" else text

test "Json.brief: the same as cutting the whole text, for values short, long, nested and just at the limit" :=
  let long := Text.repeat "é\"\n" 30
  let values := [
    JNull,
    JBool True,
    Json.int 7,
    JText "",
    JText "short",
    JText long,
    JText (Text.repeat "x" 38),
    JText (Text.repeat "x" 39),
    JText (Text.repeat "x" 40),
    JList [],
    JObject [],
    JList (List.replicate 19 (Json.int 1)),
    JList (List.replicate 20 (Json.int 1)),
    JList (List.replicate 21 (Json.int 1)),
    JList [JText long, Json.int 1],
    JList [JList [JList [JText long]], JNull],
    JObject [("a", Json.int 1), ("b", JList [JText "x", JNull])],
    JObject [(long, Json.int 1)],
    JObject [("key", JText long), ("other", JNull)],
    JObject [("k", JObject [("k", JObject [("k", JList (List.replicate 30 (JBool False)))])])],
    JObject (List.replicate 12 ("ab", Json.int 12))
  ]
  values.map Json.brief == values.map Json.Tests.briefWhole
test "Json.start: a list of a hundred thousand items is not written out" :=
  (Json.start 41 (JList (List.replicate 100000 (JText (Text.repeat "y" 100))))).length < 200
