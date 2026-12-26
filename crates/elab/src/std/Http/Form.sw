--| `Http.Form`: a body of form fields, `application/x-www-form-urlencoded`,
--| as Stripe, Twilio and every OAuth token call want one, and as a page's
--| `<form method="post">` sends it. A form is a list of names and values:
--|
--|   import Std (Http, List, Text)
--|
--|   test "a form" :=
--|     (Http.Form.write [("metadata[case]", "7 b"), ("expand", "a"), ("expand", "b")]).toText
--|       == Some "metadata%5Bcase%5D=7+b&expand=a&expand=b"
--|
--| A name with brackets in it, and one that is there twice, are only names:
--| what they mean is the API's to say. In a call and in a route it is a hole
--| of the path, `Path.from "refunds" |> .form` ([`Http.FixedPath.form`]).
--|
--| The form is the one of the WHATWG's URL standard
--| (https://url.spec.whatwg.org/#application/x-www-form-urlencoded): a space
--| is `+`; ASCII letters and digits and `*`, `-`, `.` and `_` are themselves;
--| every other byte of the text's UTF-8 is `%` and two hexadecimal digits.
--| What is written reads back as it was ([`Http.Form.readWrite`]).

--| Whether a byte stands for itself in a form: an ASCII letter or digit,
--| `*`, `-`, `.` or `_`. (An address has `~` and not `*`:
--| [`Http.Target.unreserved`].)
def Http.Form.plain (byte: Nat): Bool :=
  (97 ≤ byte ∧ byte ≤ 122)
    ∨ (65 ≤ byte ∧ byte ≤ 90)
    ∨ (48 ≤ byte ∧ byte ≤ 57)
    ∨ byte == 42
    ∨ byte == 45
    ∨ byte == 46
    ∨ byte == 95

--| The capital hexadecimal digit of a number under 16.
def Http.Form.hex (value: Nat): Byte := Byte.wrap (if value < 10 then 48 + value else 55 + value)

--| A byte of a name or a value as a form has it: itself, `+` or `%XX`.
def Http.Form.writeByte (byte: Byte): List Byte :=
  if Http.Form.plain byte.value then [byte]
  else if byte.value == 32 then [Byte.wrap 43]
  else [Byte.wrap 37, Http.Form.hex (byte.value / 16), Http.Form.hex (byte.value % 16)]

--| One field: `name=value`.
def Http.Form.writeField (field: (Text, Text)): List Byte :=
  field.fst.utf8.toList.flatMap Http.Form.writeByte
    ++ [Byte.wrap 61, ..field.snd.utf8.toList.flatMap Http.Form.writeByte]

--| The fields, with `&` between them.
def Http.Form.writeFields: (fields: List (Text, Text)) → List Byte
  | [] => []
  | [field] => Http.Form.writeField field
  | [field, ..rest] => Http.Form.writeField field ++ [Byte.wrap 38, ..Http.Form.writeFields rest]

--| The body that says these fields, in order: `amount=5&note=a+b%26c`. With
--| none it is empty.
def Http.Form.write (fields: List (Text, Text)): Bytes := Bytes.fromList (Http.Form.writeFields fields)

--| The text of a name or a value whose bytes, unescaped, are `held`, newest
--| first. `None` if they aren't UTF-8.
def Http.Form.held (held: List Byte): Option Text := (Bytes.fromList held.reverse).toText

--| The fields once one has ended, newest first: `name` is its name if it had
--| a `=`. A field with nothing in it, as between `&&`, is none.
def Http.Form.ended (done: List (Text, Text)) (name: Option Text) (held: List Byte): Option (List (Text, Text)) :=
  match Http.Form.held held, name with
    | None, _ => None
    | Some value, Some known => Some [(known, value), ..done]
    | Some alone, None => Some (if held.isEmpty then done else [(alone, ""), ..done])

--| [`Http.Form.read`] from inside a form: `done` are the fields before,
--| newest first, `name` this one's name if its `=` has been read, and `held`
--| the bytes since, unescaped and newest first.
@[tailrec]
def Http.Form.readOnto (done: List (Text, Text)) (name: Option Text) (held: List Byte):
    (bytes: List Byte) → Option (List (Text, Text))
  | [] => (Http.Form.ended done name held).map List.reverse
  | [byte, ..rest] =>
    if byte.value == 38 then
      match Http.Form.ended done name held with
        | Some fields => Http.Form.readOnto fields None [] rest
        | None => None
    else if byte.value == 61 ∧ name.isNone then
      match Http.Form.held held with
        | Some found => Http.Form.readOnto done (Some found) [] rest
        | None => None
    else if byte.value == 43 then Http.Form.readOnto done name [Byte.wrap 32, ..held] rest
    else if byte.value == 37 then
      match rest with
        | [high, low, ..after] =>
          match high.hexDigit, low.hexDigit with
            | Some h, Some l => Http.Form.readOnto done name [Byte.wrap (h * 16 + l), ..held] after
            | _, _ => None
        | _ => None
    else Http.Form.readOnto done name [byte, ..held] rest

--| The fields that a body says, in order. A field with no `=` has an empty
--| value, and what is between two `&` with nothing in it is no field. `None`
--| for a `%` that isn't followed by two hexadecimal digits, and for a name
--| or a value that isn't UTF-8. (A browser reads those too, as they stand or
--| with U+FFFD; a service had better say that it can't.)
def Http.Form.read (body: Bytes): Option (List (Text, Text)) := Http.Form.readOnto [] None [] body.toList

--| The refusal of a body that is no form: 400, `bad_body`.
def Http.Form.unread: Http.ApiError := {
  status = Http.Status.badRequest,
  code = "bad_body",
  message = "the body is no form: it has a bad escape, or text that isn't UTF-8",
  details = JObject []
}

--| The request's body as form fields, or a 400 with the code `bad_body`. The
--| request's `content-type` isn't looked at, as [`Http.Request.json`]
--| doesn't.
def Http.Request.form (request: Http.Request): {Throw Http.ApiError} List (Text, Text) :=
  (Http.Form.read request.body).orThrow Http.Form.unread

-- That what is written reads back

--| A digit reads back.
theorem Http.Form.hexBack ∀ (value: Nat) (small: value < 16): (Http.Form.hex value).hexDigit = Some value :=
  match digit: value < 10 with
    | True => rewrite Byte.valueWrap (48 + value) (arithmetic) then cases then arithmetic
    | False => rewrite Byte.valueWrap (55 + value) (arithmetic) then cases then arithmetic

--| A byte is its two digits together.
theorem Http.Form.digitsWhole ∀ (byte: Byte): Byte.wrap (byte.value / 16 * 16 + byte.value % 16) = byte :=
  calc Byte.wrap (byte.value / 16 * 16 + byte.value % 16)
    _ = Byte.wrap byte.value := Eq.cong Byte.wrap (arithmetic)
    _ = byte := Byte.wrapValue byte

--| Reading a byte that was written holds that byte.
theorem Http.Form.readByte ∀ (done: List (Text, Text)) (name: Option Text) (held: List Byte)
    (byte: Byte) (rest: List Byte):
    Http.Form.readOnto done name held (Http.Form.writeByte byte ++ rest)
      = Http.Form.readOnto done name [byte, ..held] rest :=
  match isPlain: Http.Form.plain byte.value with
    | True =>
      let notAnd: (byte.value == 38) = False := arithmetic
      let notEquals: (byte.value == 61) = False := arithmetic
      let notPlus: (byte.value == 43) = False := arithmetic
      let notPercent: (byte.value == 37) = False := arithmetic
      rewrite notAnd, notEquals, notPlus, notPercent
    | False =>
      match space: byte.value == 32 with
        | True =>
          let isSpace: Byte.wrap 32 = byte := rewrite <- (space.read: byte.value = 32) then Byte.wrapValue byte
          rewrite isSpace
        | False =>
          rewrite Http.Form.hexBack (byte.value / 16) (arithmetic),
              Http.Form.hexBack (byte.value % 16) (arithmetic),
              Http.Form.digitsWhole byte

--| Reading bytes that were written holds those bytes.
theorem Http.Form.readBytes ∀ (done: List (Text, Text)) (name: Option Text) (held bytes rest: List Byte):
    Http.Form.readOnto done name held (bytes.flatMap Http.Form.writeByte ++ rest)
      = Http.Form.readOnto done name (bytes.reverse ++ held) rest :=
  match bytes with
    | [] => byComputing
    | [byte, ..more] =>
      let written := more.flatMap Http.Form.writeByte
      calc Http.Form.readOnto done name held ((Http.Form.writeByte byte ++ written) ++ rest)
        _ = Http.Form.readOnto done name held (Http.Form.writeByte byte ++ (written ++ rest)) :=
          Eq.cong (Http.Form.readOnto done name held) (List.appendAssoc _ _ _)
        _ = Http.Form.readOnto done name [byte, ..held] (written ++ rest) := Http.Form.readByte _ _ _ _ _
        _ = Http.Form.readOnto done name (more.reverse ++ [byte, ..held]) rest := Http.Form.readBytes _ _ _ more rest
        _ = Http.Form.readOnto done name ([byte, ..more].reverse ++ held) rest :=
          Eq.cong (all => Http.Form.readOnto done name all rest) (List.reverseConsAppend byte more held).flipped

--| The bytes of a text are held as that text.
theorem Http.Form.heldText ∀ (text: Text): Http.Form.held (text.utf8.toList.reverse ++ []) = Some text :=
  rewrite List.appendNil text.utf8.toList.reverse, List.reverseReverse text.utf8.toList then Bytes.utf8RoundTrip text

--| Reading a field that was written, up to its end.
theorem Http.Form.readField ∀ (done: List (Text, Text)) (name value: Text) (rest: List Byte):
    Http.Form.readOnto done None [] (Http.Form.writeField (name, value) ++ rest)
      = Http.Form.readOnto done (Some name) (value.utf8.toList.reverse ++ []) rest :=
  let named := name.utf8.toList.flatMap Http.Form.writeByte
  let valued := value.utf8.toList.flatMap Http.Form.writeByte
  calc Http.Form.readOnto done None [] ((named ++ [Byte.wrap 61, ..valued]) ++ rest)
    _ = Http.Form.readOnto done None [] (named ++ [Byte.wrap 61, ..valued ++ rest]) :=
      Eq.cong (Http.Form.readOnto done None []) (List.appendAssoc _ _ _)
    _ = Http.Form.readOnto done None (name.utf8.toList.reverse ++ []) [Byte.wrap 61, ..valued ++ rest] :=
      Http.Form.readBytes _ _ _ _ _
    _ = Http.Form.readOnto done (Some name) [] (valued ++ rest) := rewrite Http.Form.heldText name
    _ = Http.Form.readOnto done (Some name) (value.utf8.toList.reverse ++ []) rest := Http.Form.readBytes _ _ _ _ _

--| [`Http.Form.readWrite`] after the fields `done`.
theorem Http.Form.readWriteOnto ∀ (done fields: List (Text, Text)):
    Http.Form.readOnto done None [] (Http.Form.writeFields fields) = Some (done.reverse ++ fields) :=
  match fields with
    | [] => Eq.cong Some (List.appendNil done.reverse).flipped
    | [(name, value)] =>
      calc Http.Form.readOnto done None [] (Http.Form.writeField (name, value))
        _ = Http.Form.readOnto done None [] (Http.Form.writeField (name, value) ++ []) :=
          Eq.cong (Http.Form.readOnto done None []) (List.appendNil _).flipped
        _ = Http.Form.readOnto done (Some name) (value.utf8.toList.reverse ++ []) [] :=
          Http.Form.readField done name value []
        _ = Some (done.reverse ++ [(name, value)]) :=
          rewrite Http.Form.heldText value then Eq.cong Some (List.reverseCons (name, value) done)
    | [(name, value), next, ..rest] =>
      let others := Http.Form.writeFields [next, ..rest]
      calc Http.Form.readOnto done None [] (Http.Form.writeField (name, value) ++ [Byte.wrap 38, ..others])
        _ = Http.Form.readOnto done (Some name) (value.utf8.toList.reverse ++ []) [Byte.wrap 38, ..others] :=
          Http.Form.readField done name value _
        _ = Http.Form.readOnto [(name, value), ..done] None [] others := rewrite Http.Form.heldText value
        _ = Some ([(name, value), ..done].reverse ++ [next, ..rest]) :=
          Http.Form.readWriteOnto [(name, value), ..done] [next, ..rest]
        _ = Some (done.reverse ++ [(name, value), next, ..rest]) :=
          Eq.cong Some (List.reverseConsAppend (name, value) done [next, ..rest])

--| A form reads back as the fields it was written from, whatever is in
--| their names and values.
--|
--| Proof idea: a written byte is none of `&`, `=`, `+` and `%` but where it
--| means one, so reading it holds the byte it was written from
--| ([`Http.Form.readByte`]); then by induction over a text's bytes and over
--| the fields.
theorem Http.Form.readWrite ∀ (fields: List (Text, Text)): Http.Form.read (Http.Form.write fields) = Some fields :=
  Http.Form.readWriteOnto [] fields

test "Http.Form.write: a space is +, and what is no letter, digit, *, -, . or _ is escaped" :=
  let written := (fields: List (Text, Text)) => (Http.Form.write fields).toText
  written [("metadata[case]", "a b&c=d+e"), ("é", "~*-._"), ("lines", "1\r\n2")]
    == Some "metadata%5Bcase%5D=a+b%26c%3Dd%2Be&%C3%A9=%7E*-._&lines=1%0D%0A2"
    ∧ [written [], written [("", "")], written [("a", ""), ("a", "1")]] == [Some "", Some "=", Some "a=&a=1"]

test "Http.Form.read: names twice, no `=`, nothing between two `&`, and what is no form" :=
  let read := (text: Text) => Http.Form.read text.utf8
  read "a=b&&c&=d&e=f=g+h%2b&a=" == Some [("a", "b"), ("c", ""), ("", "d"), ("e", "f=g h+"), ("a", "")]
    ∧ read "" == Some []
    ∧ ["a=%", "a=%2", "a=%zz", "%FF=1", "a=%C3"].all (text => (read text).isNone)
