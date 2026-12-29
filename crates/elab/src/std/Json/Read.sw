import Json.Error (Malformed)

-- Reading JSON text (RFC 8259): `Json.parse`. A recursive-descent reader
-- over the text's characters, a pure and total function. Its input is a
-- `List Char`, taken apart only by matching on its front, so that reading
-- from another kind of input (bytes) changes the patterns and `Json.parse`'s
-- first line, not the reader's shape.

--| Where reading stopped: the input left at that point, and what was wrong,
--| in words that quote nothing of the input unless `quoted` has it, which
--| then follows them.
type Json.Reader.Stop = {
  left: List Char,
  problem: Text,
  quoted: Option Described.Reason := None
}

--| A control character's code point, for a message.
def Json.Reader.control (char: Char): Text :=
  let code := char.toNat
  "the control character U+00${Json.hexDigit (code / 16)}${Json.hexDigit (code % 16)}"

--| What follows, for a message: `'x'`, `the end`, or a control character's
--| code point. Of these a log doesn't show the character.
def Json.Reader.found: (chars: List Char) → Described.Reason
  | [] => Described.Reason.own "the end"
  | [char, .._] =>
    if char.toNat < 32 then Described.Reason.own (Json.Reader.control char)
    else Described.Reason.quoting "'${char}'" (char => char)

--| Stops at `chars`, having expected `what`.
def Json.Reader.expected (what: Text) (chars: List Char): Result a Json.Reader.Stop :=
  Err { left = chars, problem = "expected ${what}, found ", quoted = Some (Json.Reader.found chars) }

--| The input after any whitespace. RFC 8259 §2: space, tab, line feed and
--| carriage return, and no others.
def Json.Reader.space: (chars: List Char) → List Char
  | [' ', ..rest] => Json.Reader.space rest
  | ['\t', ..rest] => Json.Reader.space rest
  | ['\n', ..rest] => Json.Reader.space rest
  | ['\r', ..rest] => Json.Reader.space rest
  | chars => chars

--| The value of a hexadecimal digit, in either case.
def Json.Reader.hex (char: Char): Option Nat :=
  let code := char.toNat
  if 48 ≤ code ∧ code ≤ 57 then Some (code - 48)
  else if 97 ≤ code ∧ code ≤ 102 then Some (code - 87)
  else if 65 ≤ code ∧ code ≤ 70 then Some (code - 55)
  else None

--| The number four hexadecimal digits write.
def Json.Reader.hex4 (a b c d: Char): Option Nat :=
  match (Json.Reader.hex a, Json.Reader.hex b, Json.Reader.hex c, Json.Reader.hex d) with
    | (Some first, Some second, Some third, Some fourth) => Some (((first * 16 + second) * 16 + third) * 16 + fourth)
    | _ => None

--| A string's characters after its opening quote, up to its closing quote,
--| with what follows it. `read` holds the characters so far, last first.
--| RFC 8259 §7: the escapes are `\"`, `\\`, `\/`, `\b`, `\f`, `\n`, `\r`,
--| `\t` and `\uXXXX` (hex in either case); a character outside the Basic
--| Multilingual Plane is two `\u` escapes, a surrogate pair; a control
--| character (U+0000 to U+001F) must be escaped. An escaped surrogate
--| without its partner is refused (§8.2 calls the behaviour unpredictable):
--| it is not a character.
def Json.Reader.string (read chars: List Char): Result (Text, List Char) Json.Reader.Stop := match chars with
  | [] => Err { left = chars, problem = "a string with no closing quote" }
  | ['"', ..rest] => Ok (Text.fromList read.reverse, rest)
  | ['\\', '"', ..rest] => Json.Reader.string ['"', ..read] rest
  | ['\\', '\\', ..rest] => Json.Reader.string ['\\', ..read] rest
  | ['\\', '/', ..rest] => Json.Reader.string ['/', ..read] rest
  | ['\\', 'b', ..rest] => Json.Reader.string ['\u{8}', ..read] rest
  | ['\\', 'f', ..rest] => Json.Reader.string ['\u{c}', ..read] rest
  | ['\\', 'n', ..rest] => Json.Reader.string ['\n', ..read] rest
  | ['\\', 'r', ..rest] => Json.Reader.string ['\r', ..read] rest
  | ['\\', 't', ..rest] => Json.Reader.string ['\t', ..read] rest
  | ['\\', 'u', a, b, c, d, ..rest] =>
    match Json.Reader.hex4 a b c d with
      | None => Err { left = chars, problem = "expected four hexadecimal digits after \\u" }
      | Some unit =>
        if 55296 ≤ unit ∧ unit ≤ 56319 then
          match rest with
            | ['\\', 'u', e, f, g, h, ..after] =>
              match Json.Reader.hex4 e f g h with
                | Some low =>
                  if 56320 ≤ low ∧ low ≤ 57343 then
                    match Char.fromNat (65536 + (unit - 55296) * 1024 + (low - 56320)) with
                      | Some char => Json.Reader.string [char, ..read] after
                      | None => Err { left = chars, problem = "an escape that is not a character" }
                  else Err { left = chars, problem = "the first half of a surrogate pair without the second" }
                | None => Err { left = rest, problem = "expected four hexadecimal digits after \\u" }
            | _ => Err { left = chars, problem = "the first half of a surrogate pair without the second" }
        else
          match Char.fromNat unit with
            | Some char => Json.Reader.string [char, ..read] rest
            | None => Err { left = chars, problem = "the second half of a surrogate pair without the first" }
  | ['\\', 'u', .._] => Err { left = chars, problem = "expected four hexadecimal digits after \\u" }
  | ['\\', .._] => Err { left = chars, problem = "an escape that JSON doesn't have" }
  | [char, ..rest] =>
    if char.toNat < 32 then
      Err { left = chars, problem = "${Json.Reader.control char} in a string, where it must be escaped" }
    else Json.Reader.string [char, ..read] rest

--| How many digits a number is built from one at a time: 18, which keeps
--| the number within a machine word. A longer run is read whole
--| ([`Json.Reader.runValue`]).
def Json.Reader.shortRun: Nat := 18

--| The digits at the front, as far as a short run goes: the number they
--| write after `value`, how many there were after `count`, and what
--| follows. At a digit past [`Json.Reader.shortRun`] it stops with that
--| digit counted and not read, so a count over it says the run is a long
--| one, to be read another way.
def Json.Reader.digits (value count: Nat): (chars: List Char) → (Nat, Nat, List Char)
  | [] => (value, count, [])
  | [char, ..rest] =>
    if char.isAsciiDigit then
      if count < Json.Reader.shortRun then Json.Reader.digits (value * 10 + (char.toNat - 48)) (count + 1) rest
      else (value, count + 1, [char, ..rest])
    else (value, count, [char, ..rest])

--| The run of ASCII digits at the front of `chars`, and what follows it.
def Json.Reader.digitRun (chars: List Char): (List Char, List Char) :=
  let MkPair run rest := chars.span (.isAsciiDigit)
  (run, rest)

--| The number a run of digits spells; 0 for no digits.
-- A long run is handed to `Text.toNat` whole, not built up digit by digit
-- here, which would cost the square of its length: a running program
-- reads it with the runtime's own reader, about a second for a million
-- digits, and a number may be as long as the text.
def Json.Reader.runValue (run: List Char): Nat := (Text.fromList run).toNat.getOrElse 0

--| A number's whole part: `0` alone, or digits that don't start with 0.
def Json.Reader.wholePart (chars: List Char): Result (Nat, List Char) Json.Reader.Stop := match chars with
  | ['0', ..rest] =>
    match rest with
      | [char, .._] =>
        if char.isAsciiDigit then Err { left = chars, problem = "a number with a leading zero" } else Ok (0, rest)
      | [] => Ok (0, rest)
  | _ =>
    let (value, count, rest) := Json.Reader.digits (value := 0) (count := 0) chars
    if count == 0 then Json.Reader.expected "a digit" chars
    else if count > Json.Reader.shortRun then
      let (run, after) := Json.Reader.digitRun chars
      Ok (Json.Reader.runValue run, after)
    else Ok (value, rest)

--| A number's fraction, if it has one: the digits after the point joined
--| onto `whole`, how many there were, and what follows.
def Json.Reader.fraction (whole: Nat) (wholeChars chars: List Char): Result (Nat, Nat, List Char) Json.Reader.Stop :=
  match chars with
    | ['.', ..rest] =>
      let (value, count, after) := Json.Reader.digits whole 0 rest
      if count == 0 then Json.Reader.expected "a digit after the point" rest
      else if count > Json.Reader.shortRun then
        let (wholeRun, _) := Json.Reader.digitRun wholeChars
        let (run, afterRun) := Json.Reader.digitRun rest
        Ok (Json.Reader.runValue (wholeRun ++ run), run.length, afterRun)
      else Ok (value, count, after)
    | _ => Ok (whole, 0, chars)

--| The digits of an exponent, at least one.
def Json.Reader.exponentDigits (chars: List Char): Result (Nat, List Char) Json.Reader.Stop :=
  let (value, count, rest) := Json.Reader.digits (value := 0) (count := 0) chars
  if count == 0 then Json.Reader.expected "a digit in the exponent" chars
  else if count > Json.Reader.shortRun then
    let (run, after) := Json.Reader.digitRun chars
    Ok (Json.Reader.runValue run, after)
  else Ok (value, rest)

--| A number's exponent, 0 if it has none, and what follows.
def Json.Reader.exponent (chars: List Char): Result (Int, List Char) Json.Reader.Stop := match chars with
  | ['e', ..rest] => Json.Reader.signedExponent rest
  | ['E', ..rest] => Json.Reader.signedExponent rest
  | _ => Ok (0, chars)

--| An exponent after its `e`.
def Json.Reader.signedExponent (chars: List Char): Result (Int, List Char) Json.Reader.Stop := match chars with
  | ['-', ..rest] => (Json.Reader.exponentDigits rest).map ((value, after) => (value.toInt.neg, after))
  | ['+', ..rest] => (Json.Reader.exponentDigits rest).map ((value, after) => (value.toInt, after))
  | _ => (Json.Reader.exponentDigits chars).map ((value, after) => (value.toInt, after))

--| A number. RFC 8259 §6: an optional minus; `0` or digits not starting
--| with 0; an optional point with digits after it; an optional exponent. No
--| leading plus, no `.5` or `1.`, no `NaN` or `Infinity`. A run of digits
--| (before the point, after it, in the exponent) may be any length.
def Json.Reader.number (chars: List Char): Result (Json, List Char) Json.Reader.Stop :=
  let (negative, unsigned) := match chars with
    | ['-', ..rest] => (True, rest)
    | _ => (False, chars)
  (Json.Reader.wholePart unsigned).flatMap ((whole, afterWhole) =>
    (Json.Reader.fraction whole unsigned afterWhole).flatMap ((size, places, afterFraction) =>
      (Json.Reader.exponent afterFraction).map ((exponent, rest) =>
        let digits := if negative then size.toInt.neg else size.toInt
        (JNumber { digits, exponent = exponent - places.toInt }, rest))))

--| A value at the front of `chars` (no whitespace before it), and what
--| follows. `depth` is how many more arrays and objects may open inside one
--| another. `fuel` only shows the checker that reading ends: each nested
--| call gets one less, and `Json.parse` starts with more than the text can
--| use.
def Json.Reader.value (fuel depth: Nat) (chars: List Char): Result (Json, List Char) Json.Reader.Stop := match fuel with
  | 0 => Err { left = chars, problem = "the reader ran out of steps" }
  | Succ fuel =>
    match chars with
      | ['n', 'u', 'l', 'l', ..rest] => Ok (JNull, rest)
      | ['t', 'r', 'u', 'e', ..rest] => Ok (JBool True, rest)
      | ['f', 'a', 'l', 's', 'e', ..rest] => Ok (JBool False, rest)
      | ['"', ..rest] => (Json.Reader.string [] rest).map ((text, after) => (JText text, after))
      | ['[', ..rest] =>
        match depth with
          | 0 => Err { left = chars, problem = "arrays and objects nested too deeply" }
          | Succ depth =>
            match Json.Reader.space rest with
              | [']', ..after] => Ok (JList [], after)
              | inside => Json.Reader.items fuel depth [] inside
      | ['{', ..rest] =>
        match depth with
          | 0 => Err { left = chars, problem = "arrays and objects nested too deeply" }
          | Succ depth =>
            match Json.Reader.space rest with
              | ['}', ..after] => Ok (JObject [], after)
              | inside => Json.Reader.members fuel depth Set.empty [] inside
      | [char, .._] =>
        if char == '-' ∨ char.isAsciiDigit then Json.Reader.number chars else Json.Reader.expected "a value" chars
      | [] => Json.Reader.expected "a value" chars

--| An array's items from the next one on, to its closing bracket. `read`
--| holds the items so far, last first.
def Json.Reader.items (fuel depth: Nat) (read: List Json) (chars: List Char):
    Result (Json, List Char) Json.Reader.Stop :=
  match fuel with
    | 0 => Err { left = chars, problem = "the reader ran out of steps" }
    | Succ fuel =>
      match Json.Reader.value fuel depth chars with
        | Err stop => Err stop
        | Ok (item, rest) =>
          match Json.Reader.space rest with
            | [',', ..after] => Json.Reader.items fuel depth [item, ..read] (Json.Reader.space after)
            | [']', ..after] => Ok (JList [item, ..read].reverse, after)
            | other => Json.Reader.expected "',' or ']'" other

--| An object's entries from the next one on, to its closing brace. `read`
--| holds the entries so far, last first, and `seen` their keys: a key used
--| twice is refused (RFC 8259 §4: names should be unique, and what a reader
--| does with two is unpredictable).
def Json.Reader.members (fuel depth: Nat) (seen: Set Text) (read: List (Text, Json)) (chars: List Char):
    Result (Json, List Char) Json.Reader.Stop :=
  match fuel with
    | 0 => Err { left = chars, problem = "the reader ran out of steps" }
    | Succ fuel =>
      match chars with
        | ['"', ..afterQuote] =>
          match Json.Reader.string [] afterQuote with
            | Err stop => Err stop
            | Ok (key, afterKey) =>
              if seen.contains key then
                let quoted :=
                  Described.Reason.quoting (Json.quote key) (instead := "\"***\"") (shown => "${shown} a second time")
                Err { left = chars, problem = "the key ", quoted = Some quoted }
              else
                match Json.Reader.space afterKey with
                  | [':', ..afterColon] =>
                    match Json.Reader.value fuel depth (Json.Reader.space afterColon) with
                      | Err stop => Err stop
                      | Ok (value, rest) =>
                        match Json.Reader.space rest with
                          | [',', ..after] =>
                            Json.Reader.members fuel depth
                              (seen.insert key)
                              [(key, value), ..read]
                              (Json.Reader.space after)
                          | ['}', ..after] => Ok (JObject [(key, value), ..read].reverse, after)
                          | other => Json.Reader.expected "',' or '}'" other
                  | other => Json.Reader.expected "':'" other
        | _ => Json.Reader.expected "a key in quotes" chars

--| The line and column, both from 1, of the character `offset` characters
--| into the text. A line ends at a line feed.
def Json.Reader.position (line column: Nat): (offset: Nat) → (chars: List Char) → (Nat, Nat)
  | Succ offset, ['\n', ..rest] => Json.Reader.position (line + 1) 1 offset rest
  | Succ offset, [_, ..rest] => Json.Reader.position line (column + 1) offset rest
  | _, _ => (line, column)

--| The error for a stop in the reading of `chars`.
def Json.Reader.Stop.error (stop: Json.Reader.Stop) (chars: List Char): Json.Error :=
  let (line, column) := Json.Reader.position (line := 1) (column := 1) (chars.length - stop.left.length) chars
  Malformed line column
    (match stop.quoted with
      | None => Described.Reason.own stop.problem
      | Some quoted => { full = stop.problem ++ quoted.full, shown = stop.problem ++ quoted.shown })

--| How deeply arrays and objects may nest in a text [`Json.parse`] reads:
--| 128. RFC 8259 §9 lets a parser set such a limit; ours keeps a hostile
--| text of `[[[[…` from using the stack without bound. [`Json.parseWithin`]
--| takes another.
def Json.maxDepth: Nat := 128

--| [`Json.parse`] with a limit of your own on nesting: `[[1]]` is two
--| deep.
def Json.parseWithin (maxDepth: Nat) (text: Text): Result Json Json.Error :=
  let chars := text.toList
  -- Every nested call of the reader has read a character or will read one
  -- before the next, so twice the length is more than it can nest.
  match Json.Reader.value (2 * chars.length + 2) maxDepth (Json.Reader.space chars) with
    | Err stop => Err (stop.error chars)
    | Ok (json, rest) =>
      match Json.Reader.space rest with
        | [] => Ok json
        | other => (Json.Reader.expected "the end" other).mapError (.error chars)

--| The JSON value a text writes (RFC 8259), or where and why it isn't one.
--| Any value may be the whole text, not only an object or an array (§2),
--| with whitespace around it. Numbers are kept as written
--| ([`Json.Number`]), so no digits are lost. The file doc of `Json` lists
--| what is refused beyond the grammar: a key twice in one object, an escaped
--| surrogate without its partner, a byte order mark, and nesting deeper than
--| [`Json.maxDepth`].
def Json.parse (text: Text): Result Json Json.Error := Json.parseWithin Json.maxDepth text

--| The problem [`Json.parse`] finds, as text; "" if the text is JSON.
def Json.Reader.problem (text: Text): Text := match Json.parse text with
  | Ok _ => ""
  | Err error => error.message

test "Json.parse: every kind of value, with whitespace" :=
  Json.parse " { \"a\" : [ 1 , true , false , null , \"x\" ] ,\r\n\t\"b\" : { } , \"c\" : [ ] } "
    == Ok
      (JObject [
        ("a", JList [Json.nat 1, JBool True, JBool False, JNull, JText "x"]),
        ("b", JObject []),
        ("c", JList [])
      ])

test "Json.parse: any value may be the whole text" :=
  ["null", "true", "7", "\"x\"", "[]"].map Json.parse
    == [Ok JNull, Ok (JBool True), Ok (Json.nat 7), Ok (JText "x"), Ok (JList [])]

test "Json.parse: numbers are kept as written" :=
  ["0", "-0", "1200", "-12", "12.50", "1.2e3", "1E+2", "5e-3", "1e1000000000", "9007199254740993"].map Json.parse
    == [
      Ok (Json.nat 0),
      Ok (Json.nat 0),
      Ok (Json.nat 1200),
      Ok (Json.int (-12)),
      Ok (JNumber { digits = 1250, exponent = -2 }),
      Ok (JNumber { digits = 12, exponent = 2 }),
      Ok (JNumber { digits = 1, exponent = 2 }),
      Ok (JNumber { digits = 5, exponent = -3 }),
      Ok (JNumber { digits = 1, exponent = 1000000000 }),
      Ok (Json.nat 9007199254740993)
    ]

test "Json.parse: a number written with a point reads back as it was" :=
  Json.Tests.decimals.map (number => Json.parse number.toText) == Json.Tests.decimals.map Ok
test "Json.parse: what isn't a number" :=
  ["01", "+1", ".5", "1.", "1e", "1e+", "-", "NaN", "Infinity", "0x10", "1 2"].map Json.Reader.problem
    == ["line 1, column 1: a number with a leading zero", "line 1, column 1: expected a value, found '+'",
      "line 1, column 1: expected a value, found '.'",
      "line 1, column 3: expected a digit after the point, found the end",
      "line 1, column 3: expected a digit in the exponent, found the end",
      "line 1, column 4: expected a digit in the exponent, found the end",
      "line 1, column 2: expected a digit, found the end", "line 1, column 1: expected a value, found 'N'",
      "line 1, column 1: expected a value, found 'I'", "line 1, column 2: expected the end, found 'x'",
      "line 1, column 3: expected the end, found '2'"]

test "Json.parse: a string's escapes" :=
  Json.parse "\"\\\" \\\\ \\/ \\b \\f \\n \\r \\t \\u0041 \\u00e9 \\u00E9 \\u2028\""
    == Ok (JText "\" \\ / \u{8} \u{c} \n \r \t A é é \u{2028}")

test "Json.parse: a surrogate pair is one character, written either way" :=
  [Json.parse "\"\\uD83D\\uDE00\"", Json.parse "\"\\ud834\\udd1e\"", Json.parse "\"\u{1F600}\""]
    == [Ok (JText "\u{1F600}"), Ok (JText "\u{1D11E}"), Ok (JText "\u{1F600}")]

test "Json.parse: half a surrogate pair is refused" :=
  ["\"\\uDEAD\"", "\"\\uD83D\"", "\"\\uD83D x\"", "\"\\uD83D\\u0041\"", "\"\\uD83D\\uD83D\""].map Json.Reader.problem
    == ["line 1, column 2: the second half of a surrogate pair without the first",
      "line 1, column 2: the first half of a surrogate pair without the second",
      "line 1, column 2: the first half of a surrogate pair without the second",
      "line 1, column 2: the first half of a surrogate pair without the second",
      "line 1, column 2: the first half of a surrogate pair without the second"]

test "Json.parse: a control character in a string must be escaped" :=
  ["\"a\nb\"", "\"a\tb\"", "\"a\u{0}b\"", "\"a\u{1f}b\"", "\"a\u{7f}b\""].map Json.Reader.problem
    == ["line 1, column 3: the control character U+000a in a string, where it must be escaped",
      "line 1, column 3: the control character U+0009 in a string, where it must be escaped",
      "line 1, column 3: the control character U+0000 in a string, where it must be escaped",
      "line 1, column 3: the control character U+001f in a string, where it must be escaped", ""]

test "Json.parse: strings that are wrong in other ways" :=
  ["\"abc", "\"\\x\"", "\"\\u12G4\"", "\"\\u12\"", "'a'"].map Json.Reader.problem
    == ["line 1, column 5: a string with no closing quote", "line 1, column 2: an escape that JSON doesn't have",
      "line 1, column 2: expected four hexadecimal digits after \\u",
      "line 1, column 2: expected four hexadecimal digits after \\u", "line 1, column 1: expected a value, found '''"]

test "Json.parse: a key twice in one object is refused, also when escaped differently" :=
  ["{\"a\":1,\"b\":2,\"a\":3}", "{\"a\":1,\"\\u0061\":2}", "{\"a\":{\"a\":1},\"b\":{\"a\":2}}"].map Json.Reader.problem
    == ["line 1, column 14: the key \"a\" a second time", "line 1, column 8: the key \"a\" a second time", ""]

test "Json.parse: nesting up to the limit, and no deeper" :=
  [
    Json.parseWithin 2 "[[1]]" |> .isOk,
    Json.parseWithin 2 "[{\"a\":1}]" |> .isOk,
    Json.parseWithin 2 "[[[1]]]" |> .isOk,
    Json.parseWithin 2 "[{\"a\":[]}]" |> .isOk,
    Json.parseWithin 2 "[[1],[2],{\"a\":3}]" |> .isOk
  ]
    == [True, True, False, False, True]
    ∧ Json.Reader.problem (Text.fromList (List.replicate 129 '['))
      == "line 1, column 129: arrays and objects nested too deeply"
    ∧ (Json.parse (Text.fromList (List.replicate 128 '[' ++ List.replicate 128 ']'))).isOk

test "Json.parse: a number may have any count of digits, before the point, after it and in the exponent" :=
  let long := "9".repeat 3000
  Json.parse long == Ok (JNumber { digits = (Nat.pow 10 3000 - 1).toInt, exponent = 0 })
    ∧ Json.parse ("-0." ++ long) == Ok (JNumber { digits = (Nat.pow 10 3000 - 1).toInt.neg, exponent = -3000 })
    ∧ (Json.parse ("1e" ++ long)).isOk
    ∧ ["123.456e-789", "[1, 1234]", "0.1234", "1e1234", "-1234", "10.010"].map Json.parse
      == [
        Ok (JNumber { digits = 123456, exponent = -792 }),
        Ok (JList [JNumber { digits = 1, exponent = 0 }, JNumber { digits = 1234, exponent = 0 }]),
        Ok (JNumber { digits = 1234, exponent = -4 }),
        Ok (JNumber { digits = 1, exponent = 1234 }),
        Ok (JNumber { digits = -1234, exponent = 0 }),
        Ok (JNumber { digits = 10010, exponent = -3 })
      ]

test "Json.parse: a number at the length where it stops being built digit by digit reads the same either side" :=
  let nines := (count: Nat) => "9".repeat count
  let value := (count: Nat) => (Nat.pow 10 count - 1).toInt
  [17, 18, 19, 40].all (count =>
    Json.parse (nines count) == Ok (JNumber { digits = value count, exponent = 0 })
      ∧ Json.parse ("-" ++ nines count ++ "." ++ nines 3)
        == Ok (JNumber { digits = (value (count + 3)).neg, exponent = -3 })
      ∧ Json.parse ("1." ++ nines count ++ "e" ++ nines count)
        == Ok
          (JNumber { digits = (Nat.pow 10 count + Nat.pow 10 count - 1).toInt, exponent = value count - count.toInt })
      ∧ Json.parse ("0." ++ nines count) == Ok (JNumber { digits = value count, exponent = (count.toInt).neg }))
    ∧ Json.Reader.problem ("1" ++ nines 30 ++ ".")
      == "line 1, column 33: expected a digit after the point, found the end"
    ∧ Json.Reader.problem ("0" ++ nines 30) == "line 1, column 1: a number with a leading zero"
    ∧ Json.Reader.problem ("1e" ++ nines 30 ++ "x") == "line 1, column 33: expected the end, found 'x'"

test "Json.parse: where the text stops being JSON" :=
  ["", "  ", "[1,]", "[1 2]", "{\"a\" 1}", "{\"a\":1,}", "{a:1}", "[1", "{\"a\":1}\n{\"b\":2}", "[\n  1,\n  tru\n]",
        "\u{feff}[]", "nul", "[1]\u{a0}"].map Json.Reader.problem
    == ["line 1, column 1: expected a value, found the end", "line 1, column 3: expected a value, found the end",
      "line 1, column 4: expected a value, found ']'", "line 1, column 4: expected ',' or ']', found '2'",
      "line 1, column 6: expected ':', found '1'", "line 1, column 8: expected a key in quotes, found '}'",
      "line 1, column 2: expected a key in quotes, found 'a'", "line 1, column 3: expected ',' or ']', found the end",
      "line 2, column 1: expected the end, found '{'", "line 3, column 3: expected a value, found 't'",
      "line 1, column 1: expected a value, found '\u{feff}'", "line 1, column 1: expected a value, found 'n'",
      "line 1, column 4: expected the end, found '\u{a0}'"]

test "Json.parse: reads back what toText writes" :=
  let json := JObject [
    ("text", JText "a\"b\\c\n\u{1}é\u{1F600}"),
    ("numbers", JList [Json.int (-5), JNumber { digits = 125, exponent = -1 }]),
    ("", JObject [("nested", JList [JNull, JBool False])])
  ]
  Json.parse json.toText == Ok json
