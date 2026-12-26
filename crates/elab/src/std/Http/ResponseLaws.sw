import Http.ResponseReader (Head)
import Http.ResponseReader.Took (Another, Headed)
import Http.ResponseReader.Looked (Ended)
import Http.ResponseReader.Ending (NoBody, Counted)

--| The law of a response's bytes: what [`Http.Response.toBytes`] writes,
--| [`Http.readResponse`] reads back.
--|
--| [`Http.Response.readBack`] says it, for every response, method and
--| limits that [`Http.Response.ReadsBack`] holds of; what is read is
--| [`Http.Response.received`]. The rest of this file is its proof:
--|
--| - a line, its end and more bytes are read as the line
--|   ([`Http.ResponseLaws.lineReads`]);
--| - a header's line is read as the header
--|   ([`Http.ResponseLaws.headerReads`]), and so are many
--|   ([`Http.ResponseLaws.blockReads`]);
--| - every status there is has a line that is read as its code
--|   ([`Http.ResponseLaws.everyCode`]);
--| - the length that is written says where the body ends
--|   ([`Http.ResponseLaws.endingIs`]).
-- A file of its own, so that programs using `Http` don't check these
-- proofs.

--| None of these bytes is a line feed.
def Http.ResponseLaws.NoLineFeed (bytes: List Byte): Prop := List.All (.value ≠ 10) bytes

--| Two pieces without a line feed make one without.
theorem Http.ResponseLaws.noLineFeedAppend ∀ (a b: List Byte)
    (first: Http.ResponseLaws.NoLineFeed a)
    (second: Http.ResponseLaws.NoLineFeed b):
    Http.ResponseLaws.NoLineFeed (a ++ b) :=
  match a, first with
    | [], first => second
    | [byte, ..rest], first => Both first.left (Http.ResponseLaws.noLineFeedAppend rest b first.right second)

--| The first line feed is found right after a piece that has none.
theorem Http.ResponseLaws.lineFeedFound ∀ (line rest: List Byte) (at: Nat)
    (clean: Http.ResponseLaws.NoLineFeed line):
    Bytes.findIn "\n".utf8.toList at (line ++ [Byte.wrap 10, ..rest]) = Some (at + line.length) :=
  match line, clean with
    | [], clean => byComputing
    | [byte, ..others], clean =>
      match same: byte == Byte.wrap 10 with
        | True => (clean.left (Eq.cong (.value) (DecEq.sound same))).impossible
        | False =>
          rewrite Http.ResponseLaws.lineFeedFound others rest (at + 1) clean.right then Eq.cong Some (arithmetic)

--| A line and its carriage return have no line feed.
theorem Http.ResponseLaws.crlfClean ∀ (line: Bytes)
    (clean: Http.ResponseLaws.NoLineFeed line.toList):
    Http.ResponseLaws.NoLineFeed (line.append "\r".utf8).toList :=
  Http.ResponseLaws.noLineFeedAppend line.toList "\r".utf8.toList clean (cases, ())

--| A search for a line's end finds the line feed after it.
theorem Http.ResponseLaws.lineEnd ∀ (line rest: Bytes) (left: Nat)
    (clean: Http.ResponseLaws.NoLineFeed line.toList)
    (room: line.length + 2 ≤ left):
    ((line.append (Http.Wire.crlf.append rest)).take left).find 0 "\n".utf8 = Some (line.length + 1) :=
  let whole := line.append Http.Wire.crlf
  let size: whole.length = line.length + 2 := Bytes.lengthAppend line Http.Wire.crlf
  let here: whole.find 0 "\n".utf8 = Some (line.length + 1) := calc whole.find 0 "\n".utf8
    _ = ((line.append "\r".utf8).append "\n".utf8).find 0 "\n".utf8 :=
      rewrite Bytes.appendAssoc line "\r".utf8 "\n".utf8
    _ = Some (0 + (line.append "\r".utf8).length) :=
      Http.ResponseLaws.lineFeedFound (line.append "\r".utf8).toList [] 0 (Http.ResponseLaws.crlfClean line clean)
    _ = Some (line.length + 1) := Eq.cong Some (arithmetic [Bytes.lengthAppend line "\r".utf8])
  rewrite <- Bytes.appendAssoc line Http.Wire.crlf rest,
      Bytes.takeAppend whole rest left,
      Bytes.takeAll whole left (arithmetic) then
    Bytes.findAppendFound whole _ 0 "\n".utf8 (line.length + 1) here

--| Bytes with a carriage return put after them end with one.
theorem Http.ResponseLaws.endsWithOwn ∀ (line: Bytes): (line.append "\r".utf8).endsWith "\r".utf8 = True :=
  let size := Bytes.lengthAppend line "\r".utf8
  let dropped: (line.append "\r".utf8).drop ((line.append "\r".utf8).length - 1) = "\r".utf8 :=
    rewrite size, Nat.addSub line.length 1 then Bytes.dropAppendLength line "\r".utf8
  (Bool.andReads _ _).backward (Both (arithmetic) ((DecEq.decide _ _).complete dropped))

--| How a line's end cuts the bytes: the line has its carriage return, and
--| what is before and after the line end is what was put there.
type Http.ResponseLaws.Cut (line rest: Bytes): Prop = {
  ends: ((line.append (Http.Wire.crlf.append rest)).take (line.length + 1)).endsWith "\r".utf8 = True,
  before: (line.append (Http.Wire.crlf.append rest)).take line.length = line,
  after: (line.append (Http.Wire.crlf.append rest)).drop (line.length + 2) = rest
}

--| A line, its end and more bytes are cut so.
theorem Http.ResponseLaws.cutAt ∀ (line rest: Bytes): Http.ResponseLaws.Cut line rest :=
  let size := Bytes.lengthAppend line "\r".utf8
  let size2 := Bytes.lengthAppend line Http.Wire.crlf
  let front: (line.append (Http.Wire.crlf.append rest)).take (line.length + 1) = line.append "\r".utf8 :=
    rewrite <- size, <- Bytes.appendAssoc line "\r".utf8 ("\n".utf8.append rest) then
      Bytes.takeAppendLength (line.append "\r".utf8) ("\n".utf8.append rest)
  {
    ends = (rewrite front then Http.ResponseLaws.endsWithOwn line),
    before = Bytes.takeAppendLength line (Http.Wire.crlf.append rest),
    after = (rewrite <- size2, <- Bytes.appendAssoc line Http.Wire.crlf rest then
      Bytes.dropAppendLength (line.append Http.Wire.crlf) rest)
  }

--| The reader of a head takes a line that wants another, and goes on with
--| the bytes after its end.
theorem Http.ResponseLaws.lineReads ∀ (limits: Http.Limits) (silent: Bool) (head next: Head) (line rest: Bytes)
    (clean: Http.ResponseLaws.NoLineFeed line.toList)
    (room: line.length + 2 ≤ head.left)
    (took: Throw.toResult (() => Http.ResponseReader.take limits silent head line) = Ok (Another next)):
    Http.ResponseReader.lines limits silent head 0 (line.append (Http.Wire.crlf.append rest))
      = Http.ResponseReader.lines limits silent { next | left = head.left - (line.length + 2) } 0 rest :=
  let cuts := Http.ResponseLaws.cutAt line rest
  let whole := line.append (Http.Wire.crlf.append rest)
  calc Http.ResponseReader.lines limits silent head 0 whole
    _ = Http.ResponseReader.lines limits silent { next | left = head.left - (line.length + 2) } 0 rest :=
      rewrite Http.ResponseReader.lines.unfold limits silent head 0 whole,
          Http.ResponseLaws.lineEnd line rest head.left clean room,
          cuts.ends,
          cuts.before,
          took,
          cuts.after

--| The reader of a head stops at the line that ends it, with the bytes
--| after that.
theorem Http.ResponseLaws.lineEnds ∀ (limits: Http.Limits) (silent: Bool) (head: Head) (line rest: Bytes)
    (response: Http.Response) (ending: Http.ResponseReader.Ending)
    (clean: Http.ResponseLaws.NoLineFeed line.toList)
    (room: line.length + 2 ≤ head.left)
    (took: Throw.toResult (() => Http.ResponseReader.take limits silent head line) = Ok (Headed response ending)):
    Http.ResponseReader.lines limits silent head 0 (line.append (Http.Wire.crlf.append rest))
      = Ended response ending rest :=
  let cuts := Http.ResponseLaws.cutAt line rest
  let whole := line.append (Http.Wire.crlf.append rest)
  calc Http.ResponseReader.lines limits silent head 0 whole
    _ = Ended response ending rest :=
      rewrite Http.ResponseReader.lines.unfold limits silent head 0 whole,
          Http.ResponseLaws.lineEnd line rest head.left clean room,
          cuts.ends,
          cuts.before,
          took,
          cuts.after

--| Bytes whose values aren't 10 hold no line feed.
theorem Http.ResponseLaws.noTen ∀ (bytes: List Byte)
    (values: List.All (value => value ≠ 10) (bytes.map .value)):
    Http.ResponseLaws.NoLineFeed bytes :=
  match bytes, values with
    | [], values => ()
    | [byte, ..rest], values => Both values.left (Http.ResponseLaws.noTen rest values.right)

--| Only a line feed's own UTF-8 has the byte 10.
theorem Http.ResponseLaws.charClean ∀ (char: Char)
    (other: char.toNat ≠ 10):
    Http.ResponseLaws.NoLineFeed (Char.utf8Bytes char) :=
  Http.ResponseLaws.noTen
    (Char.utf8Bytes char)
    (rewrite Char.utf8BytesValues char then
      match small: Nat.leq char.toNat 127 with
        | True => (other, ())
        | False =>
          match Nat.leq char.toNat 2047 with
            | True => (arithmetic, arithmetic, ())
            | False =>
              match Nat.leq char.toNat 65535 with
                | True => (arithmetic, arithmetic, arithmetic, ())
                | False => (arithmetic, arithmetic, arithmetic, arithmetic, ()))

--| Characters with no line feed among them have none in their UTF-8.
theorem Http.ResponseLaws.charsClean ∀ (chars: List Char)
    (others: List.All (char => char.toNat ≠ 10) chars):
    Http.ResponseLaws.NoLineFeed (Bytes.encodeUtf8 chars) :=
  match chars, others with
    | [], others => ()
    | [char, ..rest], others =>
      Http.ResponseLaws.noLineFeedAppend _ _
        (Http.ResponseLaws.charClean char others.left)
        (Http.ResponseLaws.charsClean rest others.right)

--| A header name's characters are ASCII.
theorem Http.ResponseLaws.tokenSmall ∀ (code: Nat) (token: Http.Header.tokenChar code = True): code ≤ 126 :=
  let said: ((97 ≤ code ∧ code ≤ 122)
    ∨ (48 ≤ code ∧ code ≤ 57)
    ∨ code == 33
    ∨ (35 ≤ code ∧ code ≤ 39)
    ∨ code == 42
    ∨ code == 43
    ∨ code == 45
    ∨ code == 46
    ∨ (94 ≤ code ∧ code ≤ 96)
    ∨ code == 124
    ∨ code == 126)
    = True :=
    token
  arithmetic

--| A byte that may be in a header's name is one for the reader.
theorem Http.ResponseLaws.tokenByte ∀ (byte: Byte)
    (token: Http.Header.tokenChar byte.value = True):
    Http.Wire.isToken byte = True :=
  let said: ((97 ≤ byte.value ∧ byte.value ≤ 122)
    ∨ (48 ≤ byte.value ∧ byte.value ≤ 57)
    ∨ byte.value == 33
    ∨ (35 ≤ byte.value ∧ byte.value ≤ 39)
    ∨ byte.value == 42
    ∨ byte.value == 43
    ∨ byte.value == 45
    ∨ byte.value == 46
    ∨ (94 ≤ byte.value ∧ byte.value ≤ 96)
    ∨ byte.value == 124
    ∨ byte.value == 126)
    = True :=
    token
  arithmetic

--| [`Http.ResponseLaws.tokenByte`] for each of these bytes.
theorem Http.ResponseLaws.tokenBytesOf ∀ (bytes: List Byte)
    (tokens: List.All (value => Http.Header.tokenChar value = True) (bytes.map .value)):
    List.All (byte => Http.Wire.isToken byte = True) bytes :=
  match bytes, tokens with
    | [], tokens => ()
    | [byte, ..rest], tokens =>
      Both (Http.ResponseLaws.tokenByte byte tokens.left) (Http.ResponseLaws.tokenBytesOf rest tokens.right)

--| A header name's character is one byte, which the reader takes.
theorem Http.ResponseLaws.tokenCharBytes ∀ (char: Char)
    (token: Http.Header.tokenChar char.toNat = True):
    List.All (byte => Http.Wire.isToken byte = True) (Char.utf8Bytes char) :=
  let small: Nat.leq char.toNat 127 = True := arithmetic [Http.ResponseLaws.tokenSmall char.toNat token]
  Http.ResponseLaws.tokenBytesOf (Char.utf8Bytes char) (rewrite Char.utf8BytesValues char, small then (token, ()))

--| A header name's bytes are all ones that the reader takes for a name.
theorem Http.ResponseLaws.tokenBytes ∀ (name: List Char)
    (tokens: name.all (char => Http.Header.tokenChar char.toNat) = True):
    List.All (byte => Http.Wire.isToken byte = True) (Bytes.encodeUtf8 name) :=
  match name with
    | [] => ()
    | [char, ..rest] =>
      List.allAppend _ _ _
        (Http.ResponseLaws.tokenCharBytes char (Bool.andLeft tokens))
        (Http.ResponseLaws.tokenBytes rest (Bool.andRight tokens))

--| A header name's character is in lower case.
theorem Http.ResponseLaws.lowerChar ∀ (char: Char)
    (token: Http.Header.tokenChar char.toNat = True):
    char.toAsciiLower = char :=
  let not: Char.isAsciiUppercase char = False :=
    let said: ((97 ≤ char.toNat ∧ char.toNat ≤ 122)
      ∨ (48 ≤ char.toNat ∧ char.toNat ≤ 57)
      ∨ char.toNat == 33
      ∨ (35 ≤ char.toNat ∧ char.toNat ≤ 39)
      ∨ char.toNat == 42
      ∨ char.toNat == 43
      ∨ char.toNat == 45
      ∨ char.toNat == 46
      ∨ (94 ≤ char.toNat ∧ char.toNat ≤ 96)
      ∨ char.toNat == 124
      ∨ char.toNat == 126)
      = True :=
      token
    match low: Nat.leq char.toNat 64 with
      | True => rewrite Nat.compareOfMore 65 char.toNat (arithmetic)
      | False => rewrite Nat.compareOfLess 65 char.toNat (arithmetic), Nat.compareOfMore char.toNat 90 (arithmetic)
  rewrite not

--| A header name's characters are in lower case.
theorem Http.ResponseLaws.lowerChars ∀ (name: List Char)
    (tokens: name.all (char => Http.Header.tokenChar char.toNat) = True):
    name.map Char.toAsciiLower = name :=
  match name with
    | [] => byComputing
    | [char, ..rest] =>
      rewrite Http.ResponseLaws.lowerChar char (Bool.andLeft tokens),
          Http.ResponseLaws.lowerChars rest (Bool.andRight tokens)

--| A header's name is in lower case.
theorem Http.ResponseLaws.lowerSame ∀ (name: Text)
    (tokens: name.all (char => Http.Header.tokenChar char.toNat) = True):
    name.toAsciiLower = name :=
  Text.ext _ _ (Http.ResponseLaws.lowerChars name.toList tokens)

--| A header as [`Http.Response.toBytes`] writes it, without its line end.
def Http.ResponseLaws.printed (header: Http.Header): Bytes :=
  Bytes.concat [header.name.utf8, ": ".utf8, header.value.utf8]

--| Whether [`Http.readResponse`] gives this header back as it is: its value
--| has no blank at either end and no character that some programs end a
--| line at ([`Http.breaksLine`]), and its name isn't a length's or an
--| encoding's spelt with an underscore (`content_length`).
def Http.Header.readsBack (header: Http.Header): Bool :=
  header.value.utf8.trimBlanks == header.value.utf8
    ∧ ¬header.value.any Http.breaksLine
    ∧ ¬(header.name.contains "_" ∧ Http.Header.framing (header.name.replace "_" "-"))

--| What a header's own proof ([`Http.Header.fine`]) says of its line: the
--| name is a token and some characters long, and ends at the colon.
type Http.ResponseLaws.Shape (header: Http.Header): Prop = {
  tokens: header.name.toList.all (char => Http.Header.tokenChar char.toNat) = True,
  named: header.name.utf8.isEmpty = False,
  cut: (Http.ResponseLaws.printed header).span Http.Wire.isToken
    = (header.name.utf8, ": ".utf8.append header.value.utf8),
  whole: Http.ResponseLaws.printed header = header.name.utf8.append (": ".utf8.append header.value.utf8)
}

--| A text with characters has bytes.
theorem Http.ResponseLaws.encodedSome ∀ (name: Text) (some: ((name != ""): Bool) = True): name.utf8.isEmpty = False :=
  match name with
    | MkText [char, ..rest] =>
      arithmetic [Char.utf8BytesLength char, List.lengthAppend (Char.utf8Bytes char) (Bytes.encodeUtf8 rest)]

--| Every header's line is so.
theorem Http.ResponseLaws.shapeOf ∀ (header: Http.Header): Http.ResponseLaws.Shape header :=
  let clean := header.clean
  let tokens: header.name.toList.all (char => Http.Header.tokenChar char.toNat) = True :=
    Bool.andLeft (Bool.andRight clean)
  let whole: Http.ResponseLaws.printed header = header.name.utf8.append (": ".utf8.append header.value.utf8) :=
    Bytes.toListInjective _ _ (rewrite List.appendNil header.value.utf8.toList)
  {
    tokens,
    named = Http.ResponseLaws.encodedSome header.name (Bool.andLeft clean),
    cut = (rewrite whole then
      Bytes.spanRun Http.Wire.isToken header.name.utf8
        (" ".utf8.append header.value.utf8)
        (Byte.wrap 58)
        (Http.ResponseLaws.tokenBytes header.name.toList tokens)
        byComputing),
    whole
  }

--| The strict reader of a header line gives the header back.
theorem Http.ResponseLaws.wireReads ∀ (header: Http.Header)
    (can: Http.Header.readsBack header = True):
    Throw.toResult (() => Http.Wire.header (Http.ResponseLaws.printed header)) = Ok { header | secret = False } :=
  let is := Http.ResponseLaws.shapeOf header
  let trimmed: (" ".utf8.append header.value.utf8).trimBlanks = header.value.utf8 :=
    Bytes.trimBlanksSpace header.value.utf8 (DecEq.sound (Bool.andLeft can))
  let parsed: Http.Header.parse header.name header.value = Some { header | secret = False } :=
    let lower := Http.ResponseLaws.lowerSame header.name is.tokens
    let clean: Http.Header.fine header.name.toAsciiLower header.value = True := rewrite lower then header.clean
    Eq.trans
      (Http.Header.parse.eq.ifTrue header.name header.value clean)
      (Eq.cong Some (Http.Header.ext _ _ lower byComputing byComputing))
  let quiet: header.value.any Http.breaksLine = False := Bool.notTrue _ (Bool.andLeft (Bool.andRight can))
  let plain: (header.name.contains "_" ∧ Http.Header.framing (header.name.replace "_" "-")) = False :=
    Bool.notTrue _ (Bool.andRight (Bool.andRight can))
  rewrite is.cut,
      is.named,
      trimmed,
      Bytes.utf8RoundTrip header.name,
      Bytes.utf8RoundTrip header.value,
      parsed,
      quiet,
      plain

--| Where no character breaks a line, none is replaced.
theorem Http.ResponseLaws.replaceNone ∀ (chars: List Char)
    (none: chars.any Http.breaksLine = False):
    chars.map (char => if Http.breaksLine char then '\u{fffd}' else char) = chars :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      match breaks: Http.breaksLine char with
        | False => rewrite Http.ResponseLaws.replaceNone rest none

--| The reader of a response replaces nothing in such a value.
theorem Http.ResponseLaws.lossySame ∀ (header: Http.Header)
    (quiet: header.value.any Http.breaksLine = False):
    Text.fromList
      ((" ".utf8.append header.value.utf8).toTextLossy.toList.map (char =>
        if Http.breaksLine char then '\u{fffd}' else char))
      = " " ++ header.value :=
  let led: " ".utf8.append header.value.utf8 = (" " ++ header.value).utf8 := (Bytes.utf8Append " " header.value).flipped
  rewrite led,
      Bytes.utf8LossyRoundTrip (" " ++ header.value),
      Http.ResponseLaws.replaceNone (" " ++ header.value).toList quiet then
    Text.fromToList (" " ++ header.value)

--| A header's line reads back as the header. That it was secret isn't sent.
theorem Http.ResponseLaws.headerReads ∀ (header: Http.Header)
    (can: Http.Header.readsBack header = True):
    Throw.toResult (() => Http.ResponseReader.header (Http.ResponseLaws.printed header))
      = Ok { header | secret = False } :=
  let is := Http.ResponseLaws.shapeOf header
  let quiet: header.value.any Http.breaksLine = False := Bool.notTrue _ (Bool.andLeft (Bool.andRight can))
  let again: Bytes.concat [header.name.utf8, ":".utf8, (" " ++ header.value).utf8] = Http.ResponseLaws.printed header :=
    rewrite Bytes.utf8Append " " header.value
  let same := Http.ResponseLaws.lossySame header quiet
  rewrite is.cut then
    match framed: header.name.utf8.toAsciiLower ∈ ["content-length".utf8, "transfer-encoding".utf8] with
      | True => Http.ResponseLaws.wireReads header can
      | False => rewrite same, again then Http.ResponseLaws.wireReads header can

-- The header lines

--| Headers as they are written: each on its line.
@[allow "fold"] -- the proofs go down the list with it
def Http.ResponseLaws.block: (headers: List Http.Header) → Bytes
  | [] => Bytes.empty
  | [header, ..rest] => (Http.ResponseLaws.printed header).append (Http.Wire.crlf.append (Http.ResponseLaws.block rest))

--| The header as it is read: whether it was secret isn't sent.
def Http.ResponseLaws.unmarked (header: Http.Header): Http.Header := { header | secret = False }

--| A header's value has no line feed.
theorem Http.ResponseLaws.fineClean ∀ (value: List Char)
    (fine: value.all (char => (32 ≤ char.toNat ∧ char.toNat ≠ 127) ∨ char == '\t') = True):
    List.All (char => char.toNat ≠ 10) value :=
  match value with
    | [] => ()
    | [char, ..rest] =>
      let first: char.toNat ≠ 10 := same =>
        match tab: char == '\t' with
          | True =>
            let nine: char.toNat = 9 := Eq.cong Char.toNat (DecEq.sound tab)
            arithmetic
          | False =>
            let printing: ((32 ≤ char.toNat ∧ char.toNat ≠ 127) ∨ False) = True := Bool.andLeft fine
            arithmetic
      Both first (Http.ResponseLaws.fineClean rest (Bool.andRight fine))

--| A header's name has no line feed.
theorem Http.ResponseLaws.tokenClean ∀ (name: List Char)
    (tokens: name.all (char => Http.Header.tokenChar char.toNat) = True):
    List.All (char => char.toNat ≠ 10) name :=
  match name with
    | [] => ()
    | [char, ..rest] =>
      let first: char.toNat ≠ 10 := same => (Bool.falseNotTrue (rewrite same at (Bool.andLeft tokens))).impossible
      Both first (Http.ResponseLaws.tokenClean rest (Bool.andRight tokens))

--| A header's line has no line feed in it.
theorem Http.ResponseLaws.printedClean ∀ (header: Http.Header):
    Http.ResponseLaws.NoLineFeed (Http.ResponseLaws.printed header).toList :=
  let is := Http.ResponseLaws.shapeOf header
  rewrite is.whole then
    Http.ResponseLaws.noLineFeedAppend _ _
      (Http.ResponseLaws.charsClean header.name.toList (Http.ResponseLaws.tokenClean header.name.toList is.tokens))
      (Http.ResponseLaws.noLineFeedAppend ": ".utf8.toList _
        (cases, cases, ())
        (Http.ResponseLaws.charsClean header.value.toList
          (Http.ResponseLaws.fineClean header.value.toList (Bool.andRight (Bool.andRight header.clean)))))

--| Bytes that have a length aren't empty.
theorem Http.ResponseLaws.emptyFalse ∀ (bytes: Bytes) (some: 0 < bytes.length): bytes.isEmpty = False := arithmetic

--| A header's line isn't the blank one.
theorem Http.ResponseLaws.printedLong ∀ (header: Http.Header): 0 < (Http.ResponseLaws.printed header).length :=
  rewrite (Http.ResponseLaws.shapeOf header).whole then
    arithmetic [
      Bytes.lengthAppend header.name.utf8 (": ".utf8.append header.value.utf8),
      Bytes.lengthAppend ": ".utf8 header.value.utf8
    ]

--| A header's line adds the header to the head read so far.
theorem Http.ResponseLaws.headerTook ∀ (limits: Http.Limits) (silent: Bool) (head: Head)
    (header: Http.Header) (said: (Nat, Bool))
    (can: Http.Header.readsBack header = True)
    (after: head.status = Some said)
    (within: head.count < limits.headerLines):
    Throw.toResult (() => Http.ResponseReader.take limits silent head (Http.ResponseLaws.printed header))
      = Ok (Another { head | headers = [Http.ResponseLaws.unmarked header, ..head.headers], count = head.count + 1 }) :=
  let some: (Http.ResponseLaws.printed header).isEmpty = False :=
    Http.ResponseLaws.emptyFalse _ (Http.ResponseLaws.printedLong header)
  let few: (head.count < limits.headerLines) = True := arithmetic
  let is: Http.ResponseReader.header (Http.ResponseLaws.printed header) = Http.ResponseLaws.unmarked header :=
    Eq.trans
      (Throw.isItsResult (() => Http.ResponseReader.header (Http.ResponseLaws.printed header)))
      (Eq.cong Result.orThrow (Http.ResponseLaws.headerReads header can))
  rewrite after, some, few, is, <- after

--| The reader takes headers one line at a time, and has them all, newest
--| first, at the bytes after them.
theorem Http.ResponseLaws.blockReads ∀ (limits: Http.Limits) (silent: Bool) (headers: List Http.Header) (head: Head)
    (said: (Nat, Bool)) (rest: Bytes)
    (can: List.All (header => Http.Header.readsBack header = True) headers)
    (after: head.status = Some said)
    (within: head.count + headers.length ≤ limits.headerLines)
    (room: (Http.ResponseLaws.block headers).length ≤ head.left):
    Http.ResponseReader.lines limits silent head 0 ((Http.ResponseLaws.block headers).append rest)
      = Http.ResponseReader.lines limits silent
        { head |
          headers = (headers.map Http.ResponseLaws.unmarked).reverseOnto head.headers,
          count = head.count + headers.length,
          left = head.left - (Http.ResponseLaws.block headers).length
        }
        0
        rest :=
  match headers with
    | [] => byComputing
    | [header, ..more] =>
      let line := Http.ResponseLaws.printed header
      let size: (Http.ResponseLaws.block [header, ..more]).length
        = line.length + 2 + (Http.ResponseLaws.block more).length :=
        arithmetic [
          Bytes.lengthAppend line (Http.Wire.crlf.append (Http.ResponseLaws.block more)),
          Bytes.lengthAppend Http.Wire.crlf (Http.ResponseLaws.block more)
        ]
      let next := { head | headers = [Http.ResponseLaws.unmarked header, ..head.headers], count = head.count + 1 }
      let first :=
        Http.ResponseLaws.lineReads limits silent head next line
          ((Http.ResponseLaws.block more).append rest)
          (Http.ResponseLaws.printedClean header)
          (arithmetic)
          (Http.ResponseLaws.headerTook limits silent head header said can.left after (arithmetic))
      let others :=
        Http.ResponseLaws.blockReads limits silent more
          { next | left = head.left - (line.length + 2) }
          said
          rest
          can.right
          after
          (arithmetic)
          (arithmetic)
      let joined: (Http.ResponseLaws.block [header, ..more]).append rest
        = line.append (Http.Wire.crlf.append ((Http.ResponseLaws.block more).append rest)) :=
        rewrite Bytes.appendAssoc line (Http.Wire.crlf.append (Http.ResponseLaws.block more)) rest,
            Bytes.appendAssoc Http.Wire.crlf (Http.ResponseLaws.block more) rest
      let count: head.count + 1 + more.length = head.count + [header, ..more].length := arithmetic
      let left: head.left - (line.length + 2) - (Http.ResponseLaws.block more).length
        = head.left - (Http.ResponseLaws.block [header, ..more]).length :=
        arithmetic
      rewrite joined, first, others, <- count, <- left

-- The status line

--| The status line, without its line end.
def Http.ResponseLaws.statusText (status: Http.Status): Text := "HTTP/1.1 ${status.code} ${status.reason}"

--| Whether a status line was read as this code in HTTP/1.1.
def Http.ResponseLaws.gives (code: Nat): (read: Result (Nat, Bool) Http.Refusal) → Bool
  | Ok (found, old) => found == code ∧ ¬old
  | Err _ => False

--| What [`Http.ResponseLaws.gives`] says, as an equation.
theorem Http.ResponseLaws.givesIs ∀ (code: Nat) (read: Result (Nat, Bool) Http.Refusal)
    (does: Http.ResponseLaws.gives code read = True):
    read = Ok (code, False) :=
  match read with
    | Ok (found, False) => rewrite DecEq.sound (Bool.andLeft does)
    | Ok (_, True) => (Bool.falseNotTrue (Bool.andRight does)).impossible

--| Whether the reader takes this status's line.
def Http.ResponseLaws.statusReads (status: Http.Status): Bool :=
  (Http.ResponseLaws.statusText status).toList.all (.toNat != 10)
    ∧ Http.ResponseLaws.gives status.code
      (Throw.toResult (() => Http.ResponseReader.statusLine (Http.ResponseLaws.statusText status).utf8))

--| Whether it takes the line of the status with this code, if there is one.
def Http.ResponseLaws.codeReads (code: Nat): Bool :=
  if final: 200 ≤ code ∧ code ≤ 599 then Http.ResponseLaws.statusReads { code, final } else True

--| It takes the line of each status there is, tried one by one.
theorem Http.ResponseLaws.everyCode: (List.range 200 600).all Http.ResponseLaws.codeReads = True := byComputing

-- A length's digits

--| A decimal digit's byte is read as the digit.
theorem Http.ResponseLaws.digitFirst ∀ (d acc: Nat) (rest: List Char)
    (small: d ≤ 9):
    Bytes.digitsOnto Byte.decimalDigit 10 acc (Bytes.encodeUtf8 [Nat.digitChar d, ..rest])
      = Bytes.digitsOnto Byte.decimalDigit 10 (acc * 10 + d) (Bytes.encodeUtf8 rest) :=
  match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Decimal digits' bytes are read as the number they write.
theorem Http.ResponseLaws.digitsRead ∀ (digits: List Nat) (acc: Nat)
    (are: Nat.Digits digits):
    Bytes.digitsOnto Byte.decimalDigit 10 acc (Bytes.encodeUtf8 (digits.map Nat.digitChar))
      = Some (acc * Nat.pow 10 digits.length + Nat.fromDigits digits) :=
  match digits, are with
    | [], are => Eq.cong Some (Nat.fromDigitsFrom acc [])
    | [d, ..rest], are =>
      calc Bytes.digitsOnto Byte.decimalDigit 10 acc (Bytes.encodeUtf8 ([d, ..rest].map Nat.digitChar))
        _ = Bytes.digitsOnto Byte.decimalDigit 10 (acc * 10 + d) (Bytes.encodeUtf8 (rest.map Nat.digitChar)) :=
          Http.ResponseLaws.digitFirst d acc (rest.map Nat.digitChar) are.left
        _ = Some ((acc * 10 + d) * Nat.pow 10 rest.length + Nat.fromDigits rest) :=
          Http.ResponseLaws.digitsRead rest (acc * 10 + d) are.right
        _ = Some (acc * Nat.pow 10 [d, ..rest].length + Nat.fromDigits [d, ..rest]) :=
          Eq.cong Some
            (Eq.trans (Eq.flipped (Nat.fromDigitsFrom (acc * 10 + d) rest)) (Nat.fromDigitsFrom acc [d, ..rest]))

--| What decimal digits are, as a header's value.
type Http.ResponseLaws.DigitText (chars: List Char): Prop = {
  size: (Bytes.encodeUtf8 chars).length = chars.length,
  fine: chars.all (char => (32 ≤ char.toNat ∧ char.toNat ≠ 127) ∨ char == '\t') = True,
  quiet: chars.any Http.breaksLine = False,
  solid: List.All (byte => Byte.isBlank byte = False) (Bytes.encodeUtf8 chars)
}

--| One decimal digit is so.
theorem Http.ResponseLaws.digitOne ∀ (d: Nat) (small: d ≤ 9): Http.ResponseLaws.DigitText [Nat.digitChar d] :=
  match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      { size = byComputing, fine = byComputing, quiet = byComputing, solid = (byComputing, ()) }
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Decimal digits are so.
theorem Http.ResponseLaws.digitText ∀ (digits: List Nat)
    (are: Nat.Digits digits):
    Http.ResponseLaws.DigitText (digits.map Nat.digitChar) :=
  match digits, are with
    | [], are => { size = byComputing, fine = byComputing, quiet = byComputing, solid = () }
    | [d, ..rest], are =>
      let one := Http.ResponseLaws.digitOne d are.left
      let more := Http.ResponseLaws.digitText rest are.right
      let chars := rest.map Nat.digitChar
      {
        size = (rewrite Bytes.encodeUtf8Append [Nat.digitChar d] chars,
            List.lengthAppend (Bytes.encodeUtf8 [Nat.digitChar d]) (Bytes.encodeUtf8 chars),
            one.size,
            more.size then
          arithmetic),
        fine = List.allAppendTrue [Nat.digitChar d] chars _ one.fine more.fine,
        quiet = (Http.ResponseLaws.anyJoined [Nat.digitChar d] chars Http.breaksLine one.quiet more.quiet),
        solid = (rewrite Bytes.encodeUtf8Append [Nat.digitChar d] chars then List.allAppend _ _ _ one.solid more.solid)
      }

--| A test that nothing passes in either list, nothing passes in both.
theorem Http.ResponseLaws.anyJoined ∀ (xs ys: List a) (p: a → Bool)
    (first: xs.any p = False)
    (second: ys.any p = False):
    (xs ++ ys).any p = False :=
  match xs with
    | [] => second
    | [x, ..rest] =>
      match p x with
        | False => Http.ResponseLaws.anyJoined rest ys p first second

--| A length under 10^19 reads back from its digits.
theorem Http.ResponseLaws.lengthReads ∀ (n: Nat)
    (small: n < Nat.pow 10 19):
    n.toText.utf8.toNatDecimal (maxDigits := 19) = Some n :=
  let digits := (Nat.digits n).toList
  let are: Nat.Digits digits := Nat.digitsDigits n
  let bytes: n.toText.utf8.toList = Bytes.encodeUtf8 (digits.map Nat.digitChar) :=
    Eq.cong Bytes.encodeUtf8 (Char.toTextMap n)
  let read: Bytes.digitsOnto Byte.decimalDigit 10 0 n.toText.utf8.toList = Some n :=
    rewrite bytes, Http.ResponseLaws.digitsRead digits 0 are, Nat.fromDigitsDigits n
  let size: n.toText.utf8.length = Nat.digitCount n :=
    rewrite bytes,
        (Http.ResponseLaws.digitText digits are).size,
        List.lengthMap digits Nat.digitChar,
        Nat.digitCountLength n
  let few: Nat.digitCount n ≤ 19 := Nat.digitsLengthLe n 19 (arithmetic) small
  let some: 1 ≤ Nat.digitCount n := Nat.digitsNonEmpty n
  let fits: (n.toText.utf8.isEmpty ∨ 19 < n.toText.utf8.length) = False := arithmetic
  rewrite fits, read

-- What is sent

--| The header that says how long a body is.
def Http.Header.contentLength (n: Nat): Http.Header := {
  name = "content-length",
  value = n.toText,
  clean = (Bool.andReads _ _).backward
    (Both byComputing
      (rewrite Char.toTextMap n then (Http.ResponseLaws.digitText (Nat.digits n).toList (Nat.digitsDigits n)).fine))
}

--| The length's header reads back.
theorem Http.ResponseLaws.lengthReadable ∀ (n: Nat): Http.Header.readsBack (Http.Header.contentLength n) = True :=
  let is := Http.ResponseLaws.digitText (Nat.digits n).toList (Nat.digitsDigits n)
  let bytes: n.toText.utf8.toList = Bytes.encodeUtf8 ((Nat.digits n).toList.map Nat.digitChar) :=
    Eq.cong Bytes.encodeUtf8 (Char.toTextMap n)
  let trimmed: n.toText.utf8.trimBlanks = n.toText.utf8 :=
    Bytes.trimBlanksSolid n.toText.utf8 (rewrite bytes then is.solid)
  let quiet: n.toText.any Http.breaksLine = False := rewrite Char.toTextMap n then is.quiet
  rewrite trimmed, quiet, DecEq.refl n.toText.utf8

--| The header that says that the connection closes after the response.
def Http.ResponseLaws.closeHeader: Http.Header := Http.Header.of "connection" "close"

--| The headers of the response's own that [`Http.Response.toBytes`] writes:
--| all but those that say where a message ends ([`Http.Header.framing`]).
def Http.Response.ownSent (response: Http.Response): List Http.Header :=
  response.headers.entries.filter (header => ¬Http.Header.framing header.name)

--| The headers that [`Http.Response.toBytes`] writes after the response's
--| own: the body's length, which a 204 and a 304 don't have, and
--| `connection: close` if the connection closes.
def Http.Response.addedSent (response: Http.Response) (close: Bool): List Http.Header :=
  let length := Http.Header.contentLength (if response.status.code == 205 then 0 else response.body.length)
  [..(if response.status.bodiless then [] else [length]), if close => Http.ResponseLaws.closeHeader]

--| The body that [`Http.Response.toBytes`] writes: the response's, but none
--| for a `HEAD`, a 204, a 205 or a 304.
def Http.Response.sentBody (response: Http.Response) (method: Http.Method): Bytes :=
  if response.status.bodiless ∨ response.status.code == 205 ∨ method == Http.Method.Head then Bytes.empty
  else response.body

--| These texts one after another, as bytes.
@[allow "fold"] -- the proofs go down the list with it
def Http.ResponseLaws.bytesOf: (texts: List Text) → Bytes
  | [] => Bytes.empty
  | [text, ..rest] => text.utf8.append (Http.ResponseLaws.bytesOf rest)

--| The characters of texts joined, as bytes, are each text's joined.
theorem Http.ResponseLaws.concatEach ∀ (texts: List Text):
    Bytes.encodeUtf8 (List.concat (texts.map Text.toList)) = (Http.ResponseLaws.bytesOf texts).toList :=
  match texts with
    | [] => byComputing
    | [text, ..rest] =>
      rewrite Bytes.encodeUtf8Append text.toList (List.concat (rest.map Text.toList)), Http.ResponseLaws.concatEach rest

--| Texts joined and then written are the texts written and joined.
theorem Http.ResponseLaws.concatBytes ∀ (texts: List Text):
    (Text.concat texts).utf8 = Http.ResponseLaws.bytesOf texts :=
  Bytes.toListInjective _ _
    (Eq.trans (Eq.cong Bytes.encodeUtf8 (Text.concatToList texts)) (Http.ResponseLaws.concatEach texts))

--| A header's line as [`Http.Response.toBytes`] makes it.
def Http.ResponseLaws.headerText (header: Http.Header): Text := "${header.name}: ${header.value}\r\n"

--| That line is the header's bytes and a line end.
theorem Http.ResponseLaws.lineBytes ∀ (header: Http.Header):
    (Http.ResponseLaws.headerText header).utf8 = (Http.ResponseLaws.printed header).append Http.Wire.crlf :=
  Bytes.toListInjective _ _
    (rewrite Bytes.encodeUtf8Append header.name.toList (": ".toList ++ (header.value.toList ++ "\r\n".toList)),
        Bytes.encodeUtf8Append header.value.toList "\r\n".toList,
        (Http.ResponseLaws.shapeOf header).whole,
        List.appendAssoc header.name.utf8.toList (": ".utf8.append header.value.utf8).toList Http.Wire.crlf.toList)

--| The headers' lines are the bytes that the reader is shown to take.
theorem Http.ResponseLaws.blockLines ∀ (headers: List Http.Header) (tail: List Text):
    Http.ResponseLaws.bytesOf (headers.map Http.ResponseLaws.headerText ++ tail)
      = (Http.ResponseLaws.block headers).append (Http.ResponseLaws.bytesOf tail) :=
  match headers with
    | [] => byComputing
    | [header, ..rest] =>
      rewrite Http.ResponseLaws.lineBytes header,
          Http.ResponseLaws.blockLines rest tail,
          Bytes.appendAssoc
            (Http.ResponseLaws.printed header)
            Http.Wire.crlf
            ((Http.ResponseLaws.block rest).append (Http.ResponseLaws.bytesOf tail)),
          Bytes.appendAssoc
            (Http.ResponseLaws.printed header)
            (Http.Wire.crlf.append (Http.ResponseLaws.block rest))
            (Http.ResponseLaws.bytesOf tail),
          Bytes.appendAssoc Http.Wire.crlf (Http.ResponseLaws.block rest) (Http.ResponseLaws.bytesOf tail)

--| The lines of a whole head: the status, the headers and a blank one.
def Http.ResponseLaws.headLines (response: Http.Response) (close: Bool): List Text := [
  Http.ResponseLaws.statusText response.status ++ "\r\n",
  ..(Http.Response.ownSent response ++ Http.Response.addedSent response close).map Http.ResponseLaws.headerText
    ++ ["\r\n"]
]

--| Those lines as [`Http.Response.toBytes`] lists them.
def Http.ResponseLaws.libraryLines (response: Http.Response) (close: Bool): List Text :=
  let bodiless := response.status.bodiless
  let reset := response.status.code == 205
  let own :=
    response.headers.entries.filter (header => ¬Http.Header.framing header.name)
      |> .map (header => "${header.name}: ${header.value}\r\n")
  let length := if bodiless then [] else ["content-length: ${if reset then 0 else response.body.length}\r\n"]
  let closing := if close then ["connection: close\r\n"] else []
  ["HTTP/1.1 ${response.status.code} ${response.status.reason}\r\n", ..own, ..length, ..closing, "\r\n"]

--| The status line's end can be written on it or after it.
theorem Http.ResponseLaws.firstLine ∀ (code reason: Text):
    "HTTP/1.1 ${code} ${reason}\r\n" = "HTTP/1.1 ${code} ${reason}" ++ "\r\n" :=
  Text.ext _ _ (rewrite List.appendAssoc code.toList [' ', ..reason.toList] ['\r', '\n'])

--| The two lists of lines are the same.
theorem Http.ResponseLaws.linesAre ∀ (response: Http.Response) (close: Bool):
    Http.ResponseLaws.libraryLines response close = Http.ResponseLaws.headLines response close :=
  let first := Http.ResponseLaws.firstLine response.status.code.toText response.status.reason
  let rest: (Http.Response.ownSent response ++ Http.Response.addedSent response close).map Http.ResponseLaws.headerText
    = (Http.Response.ownSent response).map Http.ResponseLaws.headerText
      ++ (Http.Response.addedSent response close).map Http.ResponseLaws.headerText :=
    List.mapAppend
      (Http.Response.ownSent response)
      (Http.Response.addedSent response close)
      Http.ResponseLaws.headerText
  let after: (Http.ResponseLaws.libraryLines response close).drop 1
    = (Http.ResponseLaws.headLines response close).drop 1 :=
    (rewrite rest,
        List.appendAssoc
          ((Http.Response.ownSent response).map Http.ResponseLaws.headerText)
          ((Http.Response.addedSent response close).map Http.ResponseLaws.headerText)
          ["\r\n"] then
      match response.status.bodiless, close with
        | True, True => byComputing
        | True, False => byComputing
        | False, True => byComputing
        | False, False => byComputing)
  calc Http.ResponseLaws.libraryLines response close
    _ = [
        Http.ResponseLaws.statusText response.status ++ "\r\n",
        ..(Http.ResponseLaws.libraryLines response close).drop 1
      ] := Eq.cong (text => [text, ..(Http.ResponseLaws.libraryLines response close).drop 1]) first
    _ = Http.ResponseLaws.headLines response close :=
      Eq.cong (texts => [Http.ResponseLaws.statusText response.status ++ "\r\n", ..texts]) after

--| [`Http.Response.toBytes`] writes that list.
theorem Http.ResponseLaws.isLibrary ∀ (response: Http.Response) (method: Http.Method) (close: Bool):
    response.toBytes method close
      = (if response.status.bodiless ∨ response.status.code == 205 ∨ method == Http.Method.Head then
           (Text.concat (Http.ResponseLaws.libraryLines response close)).utf8
         else Bytes.concat [(Text.concat (Http.ResponseLaws.libraryLines response close)).utf8, response.body]) :=
  byComputing

--| The bytes are the head's lines and then the body that is sent.
theorem Http.ResponseLaws.writesText ∀ (response: Http.Response) (method: Http.Method) (close: Bool):
    response.toBytes method close
      = (Text.concat (Http.ResponseLaws.headLines response close)).utf8.append
        (Http.Response.sentBody response method) :=
  let head := (Text.concat (Http.ResponseLaws.headLines response close)).utf8
  rewrite Http.ResponseLaws.isLibrary response method close, Http.ResponseLaws.linesAre response close then
    match nothing: response.status.bodiless ∨ response.status.code == 205 ∨ method == Http.Method.Head with
      | True => Bytes.toListInjective _ _ (List.appendNil head.toList).flipped
      | False => Bytes.toListInjective _ _ (rewrite List.appendNil response.body.toList)

--| The pieces of a response, put together from the front.
theorem Http.ResponseLaws.regroup ∀ (first end headers body: List a):
    ((first ++ end) ++ (headers ++ (end ++ []))) ++ body = first ++ (end ++ (headers ++ (end ++ body))) :=
  rewrite List.appendNil end,
      List.appendAssoc (first ++ end) (headers ++ end) body,
      List.appendAssoc first end ((headers ++ end) ++ body),
      List.appendAssoc headers end body

--| A head's lines and a body, piece by piece.
theorem Http.ResponseLaws.headBytes ∀ (first: Text) (headers: List Http.Header) (body: Bytes):
    (Text.concat [first ++ "\r\n", ..headers.map Http.ResponseLaws.headerText ++ ["\r\n"]]).utf8.append body
      = first.utf8.append
        (Http.Wire.crlf.append ((Http.ResponseLaws.block headers).append (Http.Wire.crlf.append body))) :=
  rewrite Http.ResponseLaws.concatBytes [first ++ "\r\n", ..headers.map Http.ResponseLaws.headerText ++ ["\r\n"]],
      Bytes.utf8Append first "\r\n",
      Http.ResponseLaws.blockLines headers ["\r\n"] then
    Bytes.toListInjective _ _
      (Http.ResponseLaws.regroup first.utf8.toList "\r\n".utf8.toList
        (Http.ResponseLaws.block headers).toList
        body.toList)

--| The bytes of a response, as the reader meets them: the status line, the
--| headers, a blank line and the body.
theorem Http.ResponseLaws.writes ∀ (response: Http.Response) (method: Http.Method) (close: Bool):
    response.toBytes method close
      = (Http.ResponseLaws.statusText response.status).utf8.append
        (Http.Wire.crlf.append
          ((Http.ResponseLaws.block (Http.Response.ownSent response ++ Http.Response.addedSent response close)).append
            (Http.Wire.crlf.append (Http.Response.sentBody response method)))) :=
  Eq.trans
    (Http.ResponseLaws.writesText response method close)
    (Http.ResponseLaws.headBytes
      (Http.ResponseLaws.statusText response.status)
      (Http.Response.ownSent response ++ Http.Response.addedSent response close)
      (Http.Response.sentBody response method))

--| Under a name that says where a message ends there is only what the
--| server wrote.
theorem Http.ResponseLaws.unframed ∀ (headers after: List Http.Header) (name: Text)
    (framed: Http.Header.framing name = True):
    ((headers.filter (header => ¬Http.Header.framing header.name)).map Http.ResponseLaws.unmarked ++ after).filter
      (.name == name)
      = after.filter (.name == name) :=
  match headers with
    | [] => byComputing
    | [header, ..rest] =>
      match keeps: Http.Header.framing header.name with
        | True => Http.ResponseLaws.unframed rest after name framed
        | False =>
          match same: header.name == name with
            | True =>
              (Bool.falseNotTrue (rewrite DecEq.sound same at keeps then Eq.trans keeps.flipped framed)).impossible
            | False => Http.ResponseLaws.unframed rest after name framed

--| The `content-encoding`s that are read are the response's.
theorem Http.ResponseLaws.encodings ∀ (headers after: List Http.Header)
    (none: after.filter (.name == "content-encoding") = []):
    (((headers.filter (header => ¬Http.Header.framing header.name)).map Http.ResponseLaws.unmarked ++ after).filter
      (.name == "content-encoding")).map
      (.value)
      = (headers.filter (.name == "content-encoding")).map (.value) :=
  match headers with
    | [] => rewrite none
    | [header, ..rest] =>
      match same: header.name == "content-encoding" with
        | True =>
          let free: Http.Header.framing header.name = False := rewrite DecEq.sound same
          rewrite free, same, Http.ResponseLaws.encodings rest after none
        | False =>
          match Http.Header.framing header.name with
            | True => Http.ResponseLaws.encodings rest after none
            | False => rewrite same, Http.ResponseLaws.encodings rest after none

-- The whole response

--| When a response written by [`Http.Response.toBytes`] is read back by
--| [`Http.readResponse`] under these limits: what the types don't say
--| already. Each field is a rule of the reader, and a response that breaks
--| one is read as something else or refused:
--|
--| - `headers`: each header of its own reads back
--|   ([`Http.Header.readsBack`]);
--| - `packed`: a body that is sent isn't said to be packed
--|   (`content-encoding: gzip`);
--| - `lines`, `head`, `body`: it is within the limits, in header lines, in
--|   the head's bytes (all but the body's) and in the body's;
--| - `counted`: its body is under 10^19 bytes, since a length has 19 digits
--|   at most;
--| - `named`: the request's method isn't `Other "HEAD"`, which is written as
--|   `Head` is and isn't it.
--|
--| For a response that is all known, `byComputing` proves each.
type Http.Response.ReadsBack (response: Http.Response) (method: Http.Method) (close: Bool)
    (limits: Http.Limits): Prop = {
  headers: List.All (header => Http.Header.readsBack header = True) (Http.Response.ownSent response),
  packed: Http.Response.sentBody response method = Bytes.empty
    ∨ (response.headers.getAll "content-encoding").all Http.ResponseReader.isPlain = True,
  lines: (Http.Response.ownSent response).length + (Http.Response.addedSent response close).length ≤ limits.headerLines,
  head: (response.toBytes method close).length ≤ limits.headers + (Http.Response.sentBody response method).length,
  body: (Http.Response.sentBody response method).length ≤ limits.body,
  counted: response.body.length < Nat.pow 10 19,
  named: method ≠ Http.Method.Other "HEAD"
}

--| What the other side has of a response written by
--| [`Http.Response.toBytes`]: the status, the headers that were sent (none
--| of them marked secret) and the body that was sent.
def Http.Response.received (response: Http.Response) (method: Http.Method) (close: Bool): Http.Response := {
  status = response.status,
  headers = {
    entries = (Http.Response.ownSent response).map Http.ResponseLaws.unmarked ++ Http.Response.addedSent response close
  },
  body = Http.Response.sentBody response method
}

--| Every header sent reads back, if the response's own do.
theorem Http.ResponseLaws.allOwn ∀ (response: Http.Response) (close: Bool)
    (mine: List.All (header => Http.Header.readsBack header = True) (Http.Response.ownSent response)):
    List.All
      (header => Http.Header.readsBack header = True)
      (Http.Response.ownSent response ++ Http.Response.addedSent response close) :=
  List.allAppend _ _ _ mine
    (match response.status.bodiless, close with
      | True, True => (byComputing, ())
      | True, False => ()
      | False, True => (Http.ResponseLaws.lengthReadable _, byComputing, ())
      | False, False => (Http.ResponseLaws.lengthReadable _, ()))

--| The headers that the server adds aren't secret ones.
theorem Http.ResponseLaws.plainAdded ∀ (response: Http.Response) (close: Bool):
    (Http.Response.ownSent response ++ Http.Response.addedSent response close).map Http.ResponseLaws.unmarked
      = (Http.Response.ownSent response).map Http.ResponseLaws.unmarked ++ Http.Response.addedSent response close :=
  rewrite List.mapAppend
        (Http.Response.ownSent response)
        (Http.Response.addedSent response close)
        Http.ResponseLaws.unmarked then
    match response.status.bodiless, close with
      | True, True => byComputing
      | True, False => byComputing
      | False, True => byComputing
      | False, False => byComputing

--| The reader takes every status's line.
theorem Http.ResponseLaws.codeOne ∀ (status: Http.Status): Http.ResponseLaws.statusReads status = True :=
  let inside := (Bool.andReads _ _).forward status.final
  let one: Http.ResponseLaws.codeReads status.code = True :=
    List.allMember Http.ResponseLaws.codeReads
      (List.range 200 600)
      Http.ResponseLaws.everyCode
      status.code
      (List.memRangeOf status.code 200 600 (arithmetic))
  match status with | { code, final } => Eq.trans (Http.ResponseLaws.codeReads.eq.ifTrue code final).flipped one

--| The same of characters, from a test of them.
theorem Http.ResponseLaws.cleanOf ∀ (chars: List Char)
    (none: chars.all (.toNat != 10) = True):
    List.All (char => char.toNat ≠ 10) chars :=
  match chars with
    | [] => ()
    | [char, ..rest] => Both (arithmetic [Bool.andLeft none]) (Http.ResponseLaws.cleanOf rest (Bool.andRight none))

--| The status line gives the code, and has no line feed.
theorem Http.ResponseLaws.statusTook ∀ (limits: Http.Limits) (silent: Bool) (left: Nat) (status: Http.Status):
    Http.ResponseLaws.NoLineFeed (Http.ResponseLaws.statusText status).utf8.toList
      ∧ Throw.toResult (() =>
        Http.ResponseReader.take limits silent { left } (Http.ResponseLaws.statusText status).utf8)
        = Ok (Another { status = Some (status.code, False), left }) :=
  let reads := Http.ResponseLaws.codeOne status
  let line := (Http.ResponseLaws.statusText status).utf8
  let said: Throw.toResult (() => Http.ResponseReader.statusLine line) = Ok (status.code, False) :=
    Http.ResponseLaws.givesIs status.code _ (Bool.andRight reads)
  let is: Http.ResponseReader.statusLine line = (status.code, False) :=
    Eq.trans (Throw.isItsResult (() => Http.ResponseReader.statusLine line)) (Eq.cong Result.orThrow said)
  Both
    (Http.ResponseLaws.charsClean
      (Http.ResponseLaws.statusText status).toList
      (Http.ResponseLaws.cleanOf (Http.ResponseLaws.statusText status).toList (Bool.andLeft reads)))
    (rewrite is)

--| The method that is written `HEAD` is `Head`.
theorem Http.ResponseLaws.headNamed ∀ (method: Http.Method)
    (named: method ≠ Http.Method.Other "HEAD"):
    (method.name == "HEAD") = (method == Http.Method.Head) :=
  match method with
    | Http.Method.Other token =>
      match same: token == "HEAD" with
        | True => (named (Eq.cong Http.Method.Other (DecEq.sound same))).impossible
        | False => byComputing
    | _ => byComputing

--| Where the reader takes the body to end.
def Http.ResponseLaws.endsWhere (response: Http.Response) (method: Http.Method): Http.ResponseReader.Ending :=
  if (Http.Response.sentBody response method).length == 0 then Http.ResponseReader.Ending.NoBody
  else Http.ResponseReader.Ending.Counted (Http.Response.sentBody response method).length

--| Where there can be no body, none is read, whatever length is given.
theorem Http.ResponseLaws.silentEnding ∀ (limits: Http.Limits) (silent: Bool) (status: Http.Status)
    (headers: Http.Headers) (n: Nat)
    (nothing: (silent ∨ status.bodiless) = True)
    (transfer: headers.getAll "transfer-encoding" = [])
    (lengths: headers.getAll "content-length" = [] ∨ headers.getAll "content-length" = [n.toText])
    (small: n < Nat.pow 10 19):
    Throw.toResult (() => Http.ResponseReader.ending limits silent False status headers) = Ok NoBody :=
  match lengths with
    | Inl no => rewrite transfer, no, nothing
    | Inr one =>
      let within: (n ≤ 9999999999999999999) = True := arithmetic
      rewrite nothing, transfer, one, Http.ResponseLaws.lengthReads n small, within then
        match n with
          | 0 => rewrite nothing
          | Succ _ => rewrite nothing

--| A length ends the body there.
theorem Http.ResponseLaws.countedEnding ∀ (limits: Http.Limits) (status: Http.Status) (headers: Http.Headers) (n: Nat)
    (bodied: status.bodiless = False)
    (transfer: headers.getAll "transfer-encoding" = [])
    (lengths: headers.getAll "content-length" = [n.toText])
    (small: n < Nat.pow 10 19)
    (within: n ≤ limits.body)
    (packed: n = 0 ∨ (headers.getAll "content-encoding").all Http.ResponseReader.isPlain = True):
    Throw.toResult (() => Http.ResponseReader.ending limits False False status headers)
      = Ok (if n == 0 then NoBody else Counted n) :=
  let fits: (n ≤ limits.body) = True := arithmetic
  rewrite bodied, transfer, lengths, Http.ResponseLaws.lengthReads n small, fits then
    match n, packed with
      | 0, _ => rewrite bodied
      | Succ _, Inr plain => rewrite bodied, plain

--| How long the body that is sent is, of one this long.
def Http.ResponseLaws.bodySize (status: Http.Status) (silent: Bool) (size: Nat): Nat :=
  if status.bodiless ∨ status.code == 205 ∨ silent then 0 else size

--| Where a body ends, from what the headers say.
theorem Http.ResponseLaws.endingBy ∀ (limits: Http.Limits) (silent: Bool) (status: Http.Status)
    (headers: Http.Headers) (n: Nat)
    (transfer: headers.getAll "transfer-encoding" = [])
    (lengths: headers.getAll "content-length"
      = (if status.bodiless then [] else [(if status.code == 205 then 0 else n).toText]))
    (small: n < Nat.pow 10 19)
    (within: Http.ResponseLaws.bodySize status silent n ≤ limits.body)
    (packed: Http.ResponseLaws.bodySize status silent n = 0
      ∨ (headers.getAll "content-encoding").all Http.ResponseReader.isPlain = True):
    Throw.toResult (() => Http.ResponseReader.ending limits silent False status headers)
      = Ok
        (if Http.ResponseLaws.bodySize status silent n == 0 then NoBody
         else Counted (Http.ResponseLaws.bodySize status silent n)) :=
  match bodiless: status.bodiless with
    | True =>
      Http.ResponseLaws.silentEnding limits silent status headers 0
        (rewrite bodiless then Bool.orTrue silent)
        transfer
        (Inl lengths)
        (arithmetic)
    | False =>
      match reset: status.code == 205, silent with
        | True, True =>
          Http.ResponseLaws.silentEnding limits True status headers 0 byComputing transfer (Inr lengths) (arithmetic)
        | True, False =>
          Http.ResponseLaws.countedEnding limits status headers 0 bodiless transfer lengths
            (arithmetic)
            (arithmetic)
            (Inl byComputing)
        | False, True =>
          Http.ResponseLaws.silentEnding limits True status headers n byComputing transfer (Inr lengths) small
        | False, False =>
          Http.ResponseLaws.countedEnding limits status headers n bodiless transfer lengths small within packed

--| The reader takes the body to end where it does.
theorem Http.ResponseLaws.endingIs ∀ (response: Http.Response) (method: Http.Method) (close: Bool) (limits: Http.Limits)
    (can: Http.Response.ReadsBack response method close limits):
    Throw.toResult (() =>
      Http.ResponseReader.ending limits
        (method.name == "HEAD")
        False
        response.status
        (Http.Response.received response method close).headers)
      = Ok (Http.ResponseLaws.endsWhere response method) :=
  let headers := (Http.Response.received response method close).headers
  let more := Http.Response.addedSent response close
  let entries := response.headers.entries
  let transfer: headers.getAll "transfer-encoding" = [] :=
    Eq.trans
      (Eq.cong (.map (.value)) (Http.ResponseLaws.unframed entries more "transfer-encoding" byComputing))
      (match response.status.bodiless, close with
        | True, True => byComputing
        | True, False => byComputing
        | False, True => byComputing
        | False, False => byComputing)
  let none: more.filter (.name == "content-encoding") = [] := match response.status.bodiless, close with
    | True, True => byComputing
    | True, False => byComputing
    | False, True => byComputing
    | False, False => byComputing
  let packing: headers.getAll "content-encoding" = response.headers.getAll "content-encoding" :=
    Http.ResponseLaws.encodings entries more none
  let lengths: headers.getAll "content-length"
    = (if response.status.bodiless then []
       else [(if response.status.code == 205 then 0 else response.body.length).toText]) :=
    Eq.trans
      (Eq.cong (.map (.value)) (Http.ResponseLaws.unframed entries more "content-length" byComputing))
      (match response.status.bodiless, close with
        | True, True => byComputing
        | True, False => byComputing
        | False, True => byComputing
        | False, False => byComputing)
  let size: (Http.Response.sentBody response method).length
    = Http.ResponseLaws.bodySize response.status (method == Http.Method.Head) response.body.length :=
    match response.status.bodiless ∨ response.status.code == 205 ∨ method == Http.Method.Head with
      | True => byComputing
      | False => byComputing
  let packed: Http.ResponseLaws.bodySize response.status (method == Http.Method.Head) response.body.length = 0
    ∨ (headers.getAll "content-encoding").all Http.ResponseReader.isPlain = True :=
    match can.packed with
      | Inl nothing => Inl (Eq.trans size.flipped (Eq.cong (.length) nothing))
      | Inr plain => Inr (rewrite packing then plain)
  let is :=
    Http.ResponseLaws.endingBy limits
      (method == Http.Method.Head)
      response.status
      headers
      response.body.length
      transfer
      lengths
      can.counted
      (rewrite <- size then can.body)
      packed
  rewrite Http.ResponseLaws.headNamed method can.named then Eq.trans is (rewrite size)

--| The blank line ends the head.
theorem Http.ResponseLaws.lastTook ∀ (limits: Http.Limits) (silent: Bool) (head: Head) (status: Http.Status)
    (entries: List Http.Header) (ending: Http.ResponseReader.Ending)
    (said: head.status = Some (status.code, False))
    (whole: head.whole = None)
    (all: head.headers.reverse = entries)
    (does: Throw.toResult (() => Http.ResponseReader.ending limits silent False status { entries }) = Ok ending):
    Throw.toResult (() => Http.ResponseReader.take limits silent head Bytes.empty)
      = Ok (Headed { status, headers = { entries }, body = Bytes.empty } ending) :=
  let parsed: Http.Status.parse status.code = Some status := Http.Status.parse.eq.ifTrue status.code status.final
  rewrite <- all at does then
    rewrite <- all, said, whole, parsed then
      Eq.trans
        (Throw.toResultThen
          (() => Http.ResponseReader.ending limits silent False status { entries = head.headers.reverse })
          (found => Headed { status, headers = { entries = head.headers.reverse }, body = Bytes.empty } found))
        (rewrite does)

--| The reader reads the head as it was written, and has the body left.
theorem Http.ResponseLaws.headRead ∀ (response: Http.Response) (method: Http.Method) (close: Bool) (limits: Http.Limits)
    (can: Http.Response.ReadsBack response method close limits):
    Http.ResponseReader.lines limits (method.name == "HEAD") { left = limits.headers } 0 (response.toBytes method close)
      = Ended { Http.Response.received response method close | body = Bytes.empty }
        (Http.ResponseLaws.endsWhere response method)
        (Http.Response.sentBody response method) :=
  let silent := method.name == "HEAD"
  let headers := Http.Response.ownSent response ++ Http.Response.addedSent response close
  let body := Http.Response.sentBody response method
  let first := (Http.ResponseLaws.statusText response.status).utf8
  let end := Http.Wire.crlf.append body
  let is := Http.ResponseLaws.writes response method close
  let size: (response.toBytes method close).length
    = first.length + 2 + (Http.ResponseLaws.block headers).length + 2 + body.length :=
    (rewrite is then
      arithmetic [
        Bytes.lengthAppend first (Http.Wire.crlf.append ((Http.ResponseLaws.block headers).append end)),
        Bytes.lengthAppend Http.Wire.crlf ((Http.ResponseLaws.block headers).append end),
        Bytes.lengthAppend (Http.ResponseLaws.block headers) end,
        Bytes.lengthAppend Http.Wire.crlf body
      ])
  let room := can.head
  let took := Http.ResponseLaws.statusTook limits silent limits.headers response.status
  let one :=
    Http.ResponseLaws.lineReads limits silent
      { left = limits.headers }
      { status = Some (response.status.code, False), left = limits.headers }
      first
      ((Http.ResponseLaws.block headers).append end)
      took.left
      (arithmetic)
      took.right
  let head1: Head := { status = Some (response.status.code, False), left = limits.headers - (first.length + 2) }
  let two :=
    Http.ResponseLaws.blockReads limits silent headers head1
      (response.status.code, False)
      end
      (Http.ResponseLaws.allOwn response close can.headers)
      byComputing
      (arithmetic [
        can.lines,
        List.lengthAppend (Http.Response.ownSent response) (Http.Response.addedSent response close)
      ])
      (arithmetic)
  let head2: Head := { head1 |
    headers = (headers.map Http.ResponseLaws.unmarked).reverseOnto [],
    count = 0 + headers.length,
    left = limits.headers - (first.length + 2) - (Http.ResponseLaws.block headers).length
  }
  let all: head2.headers.reverse = (Http.Response.received response method close).headers.entries :=
    Eq.trans
      (List.reverseReverse (headers.map Http.ResponseLaws.unmarked))
      (Http.ResponseLaws.plainAdded response close)
  let three :=
    Http.ResponseLaws.lineEnds limits silent head2 Bytes.empty body _ _ ()
      (arithmetic)
      (Http.ResponseLaws.lastTook limits silent head2 response.status
        (Http.Response.received response method close).headers.entries
        (Http.ResponseLaws.endsWhere response method)
        byComputing
        byComputing
        all
        (Http.ResponseLaws.endingIs response method close limits can))
  calc Http.ResponseReader.lines limits silent { left = limits.headers } 0 (response.toBytes method close)
    -- the status line
    _ = Http.ResponseReader.lines limits silent head1 0 ((Http.ResponseLaws.block headers).append end) :=
      rewrite is then one
    -- the headers
    _ = Http.ResponseReader.lines limits silent head2 0 end := two
    -- the blank line
    _ = Ended { Http.Response.received response method close | body = Bytes.empty }
        (Http.ResponseLaws.endsWhere response method)
        body := three

--| A reader that has a head and all of its body has the response.
theorem Http.ResponseLaws.restRead ∀ (reader: Http.ResponseReader) (head: Head)
    (bytes body: Bytes) (response: Http.Response)
    (stage: reader.stage = Http.ResponseReader.Stage.AtHead head 0)
    (read: Http.ResponseReader.lines reader.limits reader.silent head 0 bytes
      = Ended { response | body = Bytes.empty } (if body.length == 0 then NoBody else Counted body.length) body)
    (same: response.body = body):
    (reader.look bytes).closed = Ok response :=
  match none: body.length == 0 with
    | True =>
      let empty: response.body = Bytes.empty := Eq.trans same (Bytes.emptyOfLength body (arithmetic))
      rewrite stage, read, <- empty
    | False =>
      let enough: (body.length < body.length) = False := arithmetic
      let all: body.take body.length = body := Bytes.takeAll body body.length (arithmetic)
      rewrite stage, read, enough, all, <- same

--| **What our server writes, our client reads.** A response written by
--| [`Http.Response.toBytes`] is read by [`Http.readResponse`] as the same
--| status, headers and body: [`Http.Response.received`] says exactly what,
--| and [`Http.Response.ReadsBack`] when.
--|
--| The bytes are put in the order the reader meets them
--| ([`Http.ResponseLaws.writes`]); it takes the status line, each header
--| and the blank line in turn ([`Http.ResponseLaws.headRead`]), and then the
--| body, by the length that the server wrote.
theorem Http.Response.readBack ∀ (response: Http.Response) (method: Http.Method) (close: Bool) (limits: Http.Limits)
    (can: Http.Response.ReadsBack response method close limits):
    Http.readResponse method (response.toBytes method close) (limits := limits)
      = Ok (Http.Response.received response method close) :=
  let bytes := response.toBytes method close
  let whole: Bytes.concat [Bytes.empty, bytes] = bytes := Bytes.toListInjective _ _ (List.appendNil bytes.toList)
  let fed: Http.ResponseReader := {
    limits,
    silent = method.name == "HEAD",
    stage = Http.ResponseReader.Stage.AtHead { left = limits.headers } 0,
    pieces = [bytes],
    count = 1,
    size = 0 + bytes.length
  }
  let looked :=
    Http.ResponseLaws.restRead fed
      { left = limits.headers }
      bytes
      (Http.Response.sentBody response method)
      (Http.Response.received response method close)
      byComputing
      (Http.ResponseLaws.headRead response method close limits can)
      byComputing
  rewrite whole then looked

-- Examples and tests

--| A page with a header of its own.
def Http.ResponseLaws.Tests.page: Http.Response := (Http.okText "text/plain" "a\r\n\r\nb").withHeader "x-note" "a: b, c"

theorem Http.Response.readBackExample: Http.readResponse Http.Method.Get
      (Http.ResponseLaws.Tests.page.toBytes (method := Http.Method.Get) (close := True))
      = Ok (Http.ResponseLaws.Tests.page.received Http.Method.Get True) :=
  Http.Response.readBack Http.ResponseLaws.Tests.page Http.Method.Get True Http.Limits.default {
    headers = (byComputing, byComputing, ()),
    packed = Inr byComputing,
    lines = byComputing,
    head = byComputing,
    body = byComputing,
    counted = byComputing,
    named = cases
  }

--| Whether a page with this header is read back with it.
def Http.ResponseLaws.Tests.keeps (name value: Text)
    [auto clean: Http.Header.fine name value = True]
    [auto settable: Http.Header.framing name = False]:
    Bool :=
  let response := (Http.ok "a").withHeader name value
  match Http.readResponse Http.Method.Get (response.toBytes (method := Http.Method.Get) (close := False)) with
    | Ok read => read.headers.get name == Some value
    | Err _ => False

test "Http.Response.ReadsBack: what the reader changes or refuses is left out of it" :=
  Http.ResponseLaws.Tests.keeps "x-note" "a b"
    ∧ ¬Http.ResponseLaws.Tests.keeps "x-note" "a "
    ∧ ¬Http.ResponseLaws.Tests.keeps "x-note" "a\u{2028}b"
    ∧ ¬Http.ResponseLaws.Tests.keeps "content_length" "1"
    ∧ ¬Http.ResponseLaws.Tests.keeps "content-encoding" "gzip"

test "Http.Response.received: a HEAD, a 204 and a 205 are given no body" :=
  (Http.ResponseLaws.Tests.page.received Http.Method.Head False).body == Bytes.empty
    ∧ (Http.noContent.received Http.Method.Get False).body == Bytes.empty
    ∧ (Http.ResponseLaws.Tests.page.received Http.Method.Get False).body == Http.ResponseLaws.Tests.page.body
