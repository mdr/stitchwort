--| `Bytes`: a run of bytes, as a file, a network connection or the UTF-8 of
--| a text holds them. To proofs a `Bytes` is its list of bytes, `toList`, and
--| every operation is defined on that list, so the list lemmas carry over and
--| nothing here is an axiom. At run time (`stitchwort run`, `--native`, a
--| built executable, the playground) it is a piece of a shared buffer: a
--| start and a length, with its operations natives bound to these
--| definitions by content hash (crates/rt/src/natives.rs).
--|
--| **Cost.** When a program runs, `length`, `get`, `slice`, `take`, `drop`,
--| `splitAt` and `uncons` take O(1), and a piece shares its buffer rather
--| than copying it. A piece keeps the whole buffer alive, except that one of
--| at most 32 bytes, from a buffer of 1,024 or more, is copied. `append` and
--| `concat` copy each byte once into one new buffer, so build a long result
--| by making the list of its pieces and calling `concat`, not by appending
--| piece after piece. `find`, `startsWith`, `==`, `Text.utf8` and `toText`
--| are one pass. `toList` and `fromList` are O(n) and make a list cell per
--| byte. Under `--js` a `Bytes` is its list, and every operation here runs
--| as it is defined.
--|
--| **Text.** [`Text.utf8`] is a text's UTF-8, and [`Bytes.toText`] reads
--| UTF-8 back, strictly: `None` unless the bytes are well formed (RFC 3629:
--| no overlong forms, no surrogates, nothing above U+10FFFF), and
--| [`Bytes.utf8RoundTrip`] says the two agree. A byte literal is a text's:
--| `"HTTP/1.1".utf8`.
-- docs/proposals/http.md §1.

--| A number from 0 to 255: `Byte.wrap 65`. At run time it is the number.
type Byte = { value: Nat, small: value < 256 }

--| `Some` of the number as a byte, if it is under 256.
def Byte.ofNat (n: Nat): Option Byte := if h: n < 256 then Some { value = n, small = h } else None

--| The byte of a number's last eight bits, `n % 256`: the number itself when
--| it is under 256 ([`Byte.valueWrap`]).
def Byte.wrap (n: Nat): Byte := { value = n % 256, small = Nat.modLt n 256 }

--| Bytes with the same value are equal: their `small` proofs are too, being
--| proofs that a `Bool` is `True` ([`Bool.uniqueEq`]).
theorem Byte.mkExt ∀ (a b: Nat)
    (p: a < 256)
    (e: a = b)
    (q: b < 256):
    ({ value = a, small = p }: Byte) = { value = b, small = q } :=
  let ext :=
    J
      (b' e' => ∀ (q': b' < 256) => ({ value = a, small = p }: Byte) = { value = b', small = q' })
      (q' =>
        J
          (r e'' => ({ value = a, small = p }: Byte) = { value = a, small = r })
          byComputing
          (Bool.uniqueEq (Nat.leq (Succ a) 256) True p q'))
      e
  ext q

--| Bytes with the same value are equal.
theorem Byte.ext ∀ (x y: Byte) (e: x.value = y.value): x = y := match x, y with
  | { value = a, small = p }, { value = b, small = q } => Byte.mkExt a b p e q

--| Wrapping a number under 256 keeps it.
theorem Byte.valueWrap ∀ (n: Nat) (small: n < 256): (Byte.wrap n).value = n := Nat.modSmall n 256 small

--| A byte is what its value wraps to.
theorem Byte.wrapValue ∀ (byte: Byte): Byte.wrap byte.value = byte :=
  Byte.ext (Byte.wrap byte.value) byte (Byte.valueWrap byte.value byte.small)

--| `==` on bytes: they're equal exactly when their values are.
instance Byte.instDecEq: DecEq Byte := {
  decide = x y =>
    if h: x.value = y.value then Decidable.yes (Byte.ext x y h) else Decidable.no (e => h (Eq.cong (.value) e))
}

--| Bytes in order of their values.
instance Byte.instOrd: Ord Byte := Ord.byKey (.value) Byte.ext

--| As the expression that builds it: `Byte.wrap 65`.
instance Byte.instShow: Show Byte := Show.fromText (byte => "Byte.wrap ${byte.value}")

--| A run of bytes. To proofs it is the list of them, and every operation is
--| defined on that list; at run time it is a piece of a shared buffer.
type Bytes = { toList: List Byte }

-- Building

--| The bytes of a list, in order. O(n).
def Bytes.fromList (bytes: List Byte): Bytes := { toList = bytes }

--| The bytes of a list of numbers, each wrapped ([`Byte.wrap`]):
--| `Bytes.fromNats [13, 10]` is a line end.
def Bytes.fromNats (numbers: List Nat): Bytes := { toList = numbers.map Byte.wrap }

--| The bytes as numbers, in order. O(n).
def Bytes.toNats (bytes: Bytes): List Nat := bytes.toList.map (.value)

--| A `Bytes` lists its bytes in order: its `toList` field.
instance Bytes.instToList: ToList Bytes Byte := { toList = Bytes.toList }

--| No bytes.
def Bytes.empty: Bytes := { toList = [] }

--| The bytes of `bytes`, then those of `other`: one new buffer. To join
--| many pieces use [`Bytes.concat`], which copies each once.
def Bytes.append (bytes other: Bytes): Bytes := { toList = List.append bytes.toList other.toList }

--| The lists one after another.
def Bytes.concatLists: (pieces: List Bytes) → List Byte
  | [] => []
  | [piece, ..pieces] => List.append piece.toList (Bytes.concatLists pieces)

--| The pieces one after another: one buffer of the total length, each byte
--| copied once. How a response is built from its parts.
def Bytes.concat (pieces: List Bytes): Bytes := { toList = Bytes.concatLists pieces }

-- Reading

--| The number of bytes. O(1) when run.
def Bytes.length (bytes: Bytes): Nat := List.length bytes.toList

--| Whether there are no bytes.
def Bytes.isEmpty (bytes: Bytes): Bool := bytes.length == 0

--| The byte at `index`, counting from 0, or `None` past the end. O(1) when run.
def Bytes.get (bytes: Bytes) (index: Nat): Option Byte := List.get bytes.toList index

--| The first `count` bytes (all of them if there are fewer). O(1) when run:
--| the piece shares the buffer.
def Bytes.take (bytes: Bytes) (count: Nat): Bytes := { toList = List.take bytes.toList count }

--| The bytes after the first `count` (none if there are fewer). O(1) when
--| run: the piece shares the buffer.
def Bytes.drop (bytes: Bytes) (count: Nat): Bytes := { toList = List.drop bytes.toList count }

--| The bytes from position `from` up to, not including, `to`. It stops at
--| the end, and is empty when `to ≤ from`. O(1) when run: the piece shares
--| the buffer.
def Bytes.slice (bytes: Bytes) (from to: Nat): Bytes := bytes.drop from |> .take (to - from)

--| The first `count` bytes and the rest. O(1) when run.
def Bytes.splitAt (bytes: Bytes) (count: Nat): (Bytes, Bytes) := (bytes.take count, bytes.drop count)

--| The first byte and the rest, or `None` when there are none. O(1) when
--| run: what a reader's loop steps with.
def Bytes.uncons (bytes: Bytes): Option (Byte, Bytes) := match bytes.toList with
  | [] => None
  | [first, ..rest] => Some (first, { toList = rest })

--| Whether `bytes` begins with `prefix`: `line.startsWith "GET ".utf8`.
def Bytes.startsWith (bytes prefix: Bytes): Bool := List.startsWith bytes.toList prefix.toList

--| Where `wanted` first begins in `bytes`, counting `bytes` itself as
--| starting at position `at`.
def Bytes.findIn (wanted: List Byte): (at: Nat) → (bytes: List Byte) → Option Nat
  | at, [] => if wanted.isEmpty then Some at else None
  | at, [first, ..rest] => if List.startsWith [first, ..rest] wanted then Some at else Bytes.findIn wanted (at + 1) rest

--| The first position at or after `from` where `wanted` begins:
--| `request.find 0 "\r\n\r\n".utf8` is where a head ends. `None` when it
--| isn't there, or when `from` is past the end. A `wanted` of no bytes
--| begins at `from` itself (at the end too: `bytes.find bytes.length
--| Bytes.empty` is `Some bytes.length`). When run it takes time in
--| proportion to the two lengths added, whatever the bytes.
def Bytes.find (bytes: Bytes) (from: Nat) (wanted: Bytes): Option Nat :=
  if from ≤ bytes.length then Bytes.findIn wanted.toList from (List.drop bytes.toList from) else None

--| The position of the first byte at or after `from` that doesn't pass,
--| looking at no more than `fuel` bytes: `from + fuel` if all of those
--| pass, and the length if the bytes end first.
def Bytes.countWhile (bytes: Bytes) (passes: Byte → Bool) (from: Nat): (fuel: Nat) → Nat
  | 0 => from
  | Succ fuel =>
    match bytes.get from with
      | Some byte => if passes byte then Bytes.countWhile bytes passes (from + 1) fuel else from
      | None => from

--| The longest run of bytes at the front that all pass, and the rest:
--| `line.span isTokenByte`. Neither piece is copied when run.
def Bytes.span (bytes: Bytes) (passes: Byte → Bool): (Bytes, Bytes) :=
  bytes.splitAt (Bytes.countWhile bytes passes 0 bytes.length)

-- Equality and printing

--| `Bytes` with the same list are the same.
theorem Bytes.toListInjective ∀ (a b: Bytes) (h: a.toList = b.toList): a = b := match a, b with
  | { toList = xs }, { toList = ys } => Eq.cong (zs => ({ toList = zs }: Bytes)) h

--| Decides whether two runs of bytes are equal, byte by byte.
def Bytes.decEq (a b: Bytes): Decidable (a = b) :=
  if h: a.toList = b.toList then Decidable.yes (Bytes.toListInjective a b h)
  else Decidable.no (e => h (Eq.cong (.toList) e))

--| `==` on bytes: they're equal exactly when their lists are.
instance Bytes.instDecEq: DecEq Bytes := { decide = Bytes.decEq }

--| As the expression that builds it: `Bytes.fromNats [13, 10]`.
instance Bytes.instShow: Show Bytes :=
  Show.fromText (bytes => Text.append "Bytes.fromNats " (Show.list (n => Nat.toText n) bytes.toNats))

-- More reading

--| The bytes after the longest run at the front that all pass.
def Bytes.dropWhile (bytes: Bytes) (passes: Byte → Bool): Bytes := (bytes.span passes).snd

--| How many of the first `length` bytes are left when the run of passing
--| bytes that ends there is taken off.
def Bytes.countEndWhile (bytes: Bytes) (passes: Byte → Bool): (length: Nat) → Nat
  | 0 => 0
  | Succ before =>
    match bytes.get before with
      | Some byte => if passes byte then Bytes.countEndWhile bytes passes before else Succ before
      | None => Succ before

--| The bytes without the longest run at the end that all pass. The piece
--| shares the buffer.
def Bytes.dropEndWhile (bytes: Bytes) (passes: Byte → Bool): Bytes :=
  bytes.take (Bytes.countEndWhile bytes passes bytes.length)

--| Whether `bytes` ends with `suffix`: `line.endsWith "\r\n".utf8`.
def Bytes.endsWith (bytes suffix: Bytes): Bool :=
  suffix.length ≤ bytes.length ∧ bytes.drop (bytes.length - suffix.length) == suffix

--| Whether `wanted` occurs anywhere in `bytes`. No bytes occur in any.
def Bytes.contains (bytes wanted: Bytes): Bool := (bytes.find 0 wanted).isSome

--| Each byte changed by `change`, in one new buffer.
def Bytes.map (bytes: Bytes) (change: Byte → Byte): Bytes := { toList = bytes.toList.map change }

--| The bytes folded from the left: `step` takes the result so far and the
--| next byte. `bytes.foldLeft 0 (sum byte => sum + byte.value)`.
def Bytes.foldLeft (bytes: Bytes) (initial: a) (step: a → Byte → a): a := bytes.toList.foldLeft initial step

test "Bytes.dropWhile and dropEndWhile" :=
  "  a b ".utf8.dropWhile (byte => byte.value == 32) == "a b ".utf8
    ∧ "  a b ".utf8.dropEndWhile (byte => byte.value == 32) == "  a b".utf8
    ∧ "   ".utf8.dropEndWhile (byte => byte.value == 32) == Bytes.empty
    ∧ Bytes.empty.dropEndWhile (byte => byte.value == 32) == Bytes.empty
test "Bytes.endsWith" :=
  "line\r\n".utf8.endsWith "\r\n".utf8
    ∧ "line".utf8.endsWith Bytes.empty
    ∧ !("line".utf8.endsWith "\r\n".utf8)
    ∧ !("n".utf8.endsWith "\r\n".utf8)
test "Bytes.contains" :=
  "a=1; b=2".utf8.contains "; ".utf8
    ∧ !("a=1".utf8.contains ";".utf8)
    ∧ "a".utf8.contains Bytes.empty
    ∧ Bytes.empty.contains Bytes.empty
test "Bytes.map and foldLeft" :=
  "abc".utf8.map (byte => Byte.wrap (byte.value + 1)) == "bcd".utf8
    ∧ "abc".utf8.foldLeft 0 (sum byte => sum + byte.value) == 294

-- Text

--| The UTF-8 encoding of a character, as bytes: one to four.
def Char.utf8Bytes (char: Char): List Byte := (Char.utf8 char).map Byte.wrap

--| The UTF-8 encodings of the characters, one after another.
def Bytes.encodeUtf8: (chars: List Char) → List Byte
  | [] => []
  | [char, ..chars] => List.append (Char.utf8Bytes char) (Bytes.encodeUtf8 chars)

--| The text's UTF-8 encoding: `"HTTP/1.1".utf8`. It always exists, and
--| [`Bytes.toText`] reads it back ([`Bytes.utf8RoundTrip`]).
def Text.utf8 (text: Text): Bytes := { toList = Bytes.encodeUtf8 text.toList }

--| Whether a byte is one that continues a character in UTF-8: `10xxxxxx`.
def Bytes.isContinuation (byte: Nat): Bool := 128 ≤ byte ∧ byte ≤ 191

--| The character with this code in front of the characters decoded after
--| it, if the code is a scalar value and the rest decoded.
def Bytes.decoded (code: Nat) (rest: Option (List Char)): Option (List Char) := match Char.fromNat code, rest with
  | Some char, Some chars => Some [char, ..chars]
  | _, _ => None

--| The characters a list of byte values encodes in UTF-8, or `None` unless
--| it is well formed (RFC 3629 §4): each character in its shortest form,
--| no surrogates, nothing above U+10FFFF, and no character cut short.
def Bytes.decodeUtf8: (bytes: List Nat) → Option (List Char)
  | [] => Some []
  | [lead, ..rest] =>
    if lead < 128 then Bytes.decoded lead (Bytes.decodeUtf8 rest)
    else
      match rest with
        | [] => None
        | [second, ..rest2] =>
          if !(Bytes.isContinuation second) then None
          else if 194 ≤ lead ∧ lead ≤ 223 then
            Bytes.decoded ((lead - 192) * 64 + (second - 128)) (Bytes.decodeUtf8 rest2)
          else
            match rest2 with
              | [] => None
              | [third, ..rest3] =>
                if !(Bytes.isContinuation third) then None
                else if 224 ≤ lead ∧ lead ≤ 239 then
                  let code := (lead - 224) * 4096 + (second - 128) * 64 + (third - 128)
                  if 2048 ≤ code then Bytes.decoded code (Bytes.decodeUtf8 rest3) else None
                else
                  match rest3 with
                    | [] => None
                    | [fourth, ..rest4] =>
                      if !(Bytes.isContinuation fourth) then None
                      else if 240 ≤ lead ∧ lead ≤ 244 then
                        let code := (lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128)
                        if 65536 ≤ code then Bytes.decoded code (Bytes.decodeUtf8 rest4) else None
                      else None

--| The text these bytes are the UTF-8 of, or `None` unless they are well
--| formed UTF-8: strict, so a caller chooses what a bad body means.
def Bytes.toText (bytes: Bytes): Option Text := Option.map (Bytes.decodeUtf8 bytes.toNats) Text.fromList

--| Whether `second` may follow `lead`, the lead byte of a three-byte
--| character (224 to 239): a continuation byte, but not one that would make
--| an overlong form (after 224) or a surrogate (after 237).
def Bytes.secondOfThree (lead second: Nat): Bool :=
  (if lead ≤ 224 then 160 else 128) ≤ second
    ∧ second
      ≤ (if lead ≤ 236 then 191
         else if lead ≤ 237 then 159
         else 191)

--| Whether `second` may follow `lead`, the lead byte of a four-byte
--| character (240 to 244): a continuation byte, but not one that would make
--| an overlong form (after 240) or a code above U+10FFFF (after 244).
def Bytes.secondOfFour (lead second: Nat): Bool :=
  (if lead ≤ 240 then 144 else 128) ≤ second ∧ second ≤ (if lead ≤ 243 then 191 else 143)

--| What the byte values begin with: the code of the well-formed UTF-8
--| character at the front and how many bytes it takes, or `None` and the
--| length of the longest run at the front that begins a well-formed
--| character without finishing one (one byte when the first begins none):
--| the Unicode Standard's "maximal subpart of an ill-formed subsequence"
--| (chapter 3, D93b). `(None, 0)` for no bytes.
def Bytes.firstUtf8: (bytes: List Nat) → (Option Nat, Nat)
  | [] => (None, 0)
  | [lead, ..rest] =>
    if lead < 128 then (Some lead, 1)
    else if 194 ≤ lead ∧ lead ≤ 223 then
      match rest with
        | [second, .._] =>
          if Bytes.isContinuation second then (Some ((lead - 192) * 64 + (second - 128)), 2) else (None, 1)
        | [] => (None, 1)
    else if 224 ≤ lead ∧ lead ≤ 239 then
      match rest with
        | [second, third, .._] =>
          if !(Bytes.secondOfThree lead second) then (None, 1)
          else if Bytes.isContinuation third then (Some ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128)), 3)
          else (None, 2)
        | [second] => if Bytes.secondOfThree lead second then (None, 2) else (None, 1)
        | [] => (None, 1)
    else if 240 ≤ lead ∧ lead ≤ 244 then
      match rest with
        | [second, third, fourth, .._] =>
          if !(Bytes.secondOfFour lead second) then (None, 1)
          else if !(Bytes.isContinuation third) then (None, 2)
          else if Bytes.isContinuation fourth then
            (Some ((lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128)), 4)
          else (None, 3)
        | [second, third] =>
          if !(Bytes.secondOfFour lead second) then (None, 1)
          else if Bytes.isContinuation third then (None, 3)
          else (None, 2)
        | [second] => if Bytes.secondOfFour lead second then (None, 2) else (None, 1)
        | [] => (None, 1)
    else (None, 1)

--| The character [`Bytes.firstUtf8`] found: the one with that code, or
--| U+FFFD (the replacement character) where it found none.
def Bytes.lossyChar: (found: Option Nat) → Char
  | Some code => (Char.fromNat code).getOr '\u{FFFD}'
  | None => '\u{FFFD}'

--| The characters a list of byte values encodes in UTF-8, with one U+FFFD
--| (the replacement character) for each maximal ill-formed part
--| ([`Bytes.firstUtf8`]). `fuel` is at least the number of characters that
--| come out; the length will do.
def Bytes.decodeLossy: (fuel: Nat) → (bytes: List Nat) → List Char
  | 0, _ => []
  | Succ fuel, bytes =>
    match Bytes.firstUtf8 bytes with
      | (_, 0) => []
      | (found, Succ more) => [Bytes.lossyChar found, ..Bytes.decodeLossy fuel (bytes.drop (Succ more))]

--| The text these bytes are the UTF-8 of, with U+FFFD (the replacement
--| character) where they aren't UTF-8: for a log line, where
--| [`Bytes.toText`]'s `None` would lose the rest. A text's UTF-8 reads
--| back as the text ([`Bytes.utf8LossyRoundTrip`]). Each ill-formed part becomes one U+FFFD,
--| and a part is as long as it can be while still beginning a well-formed
--| character: a character cut short by the end or by a byte that can't
--| continue it is one U+FFFD, and a byte that begins nothing is one each.
--| That is the Unicode Standard's recommended practice (chapter 3, "U+FFFD
--| Substitution of Maximal Subparts"), what the WHATWG Encoding Standard's
--| UTF-8 decoder does, and what browsers and Rust's `from_utf8_lossy`
--| give, so the same bytes show the same in a log and in a browser.
def Bytes.toTextLossy (bytes: Bytes): Text := Text.fromList (Bytes.decodeLossy bytes.length bytes.toNats)

test "Bytes.toTextLossy: the Unicode Standard's tables 3-8 to 3-11" :=
  (Bytes.fromNats [192, 175, 224, 128, 191, 240, 129, 130, 65]).toTextLossy
    == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
    ∧ (Bytes.fromNats [237, 160, 128, 237, 191, 191, 237, 175, 65]).toTextLossy
      == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
    ∧ (Bytes.fromNats [244, 145, 146, 147, 255, 65, 128, 191, 66]).toTextLossy
      == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A\u{FFFD}\u{FFFD}B"
    ∧ (Bytes.fromNats [225, 128, 226, 240, 145, 146, 241, 191, 65]).toTextLossy == "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}A"
test "Bytes.toTextLossy: well-formed bytes, and a character cut short at the end" :=
  "h\u{E9}\u{20AC}\u{1D11E}".utf8.toTextLossy == "h\u{E9}\u{20AC}\u{1D11E}"
    ∧ ("a\u{20AC}".utf8.take 3).toTextLossy == "a\u{FFFD}"
    ∧ (Bytes.fromNats [72, 101, 108, 108, 111, 32, 240, 144, 128, 87]).toTextLossy == "Hello \u{FFFD}W"
    ∧ Bytes.empty.toTextLossy == ""
