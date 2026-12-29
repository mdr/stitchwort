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
--| at most 32 bytes, from a buffer of 1,024 or more, is copied. `append`
--| (written `a ++ b`) and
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
-- docs/proposals/http.md §1. The types `Byte` and `Bytes` are declared in the
-- core (core/Bytes.sw), because `Host.Wire` carries a `Bytes`, and so their
-- instances and `Bytes.decEq` are too (core/BytesInstances.sw), and
-- `Bytes.append`, which `++` calls. The rest is here, and `import Std (Bytes)`
-- brings both the type's name and this file.

--| `Some` of the number as a byte, if it is under 256.
def Byte.ofNat (n: Nat): Option Byte := if h: n < 256 then Some { value = n, small = h } else None

--| The byte of a number's last eight bits, `n % 256`: the number itself when
--| it is under 256 ([`Byte.valueWrap`]).
def Byte.wrap (n: Nat): Byte := { value = n % 256, small = Nat.modLt n 256 }

--| Wrapping a number under 256 keeps it.
theorem Byte.valueWrap ∀ (n: Nat) (small: n < 256): (Byte.wrap n).value = n := Nat.modSmall n 256 small

--| A byte is what its value wraps to.
theorem Byte.wrapValue ∀ (byte: Byte): Byte.wrap byte.value = byte :=
  Byte.ext (Byte.wrap byte.value) byte (Byte.valueWrap byte.value byte.small)

-- Building

--| The bytes of a list, in order. O(n).
def Bytes.fromList (bytes: List Byte): Bytes := { toList = bytes }

--| The bytes of a list of numbers, each wrapped ([`Byte.wrap`]):
--| `Bytes.fromNats [13, 10]` is a line end.
def Bytes.fromNats (numbers: List Nat): Bytes := { toList = List.map numbers Byte.wrap }

--| The bytes as numbers, in order. O(n).
def Bytes.toNats (bytes: Bytes): List Nat := List.map bytes.toList (.value)

--| Numbers under 256 come back from the bytes made of them.
theorem Bytes.toNatsFromNats ∀ (numbers: List Nat)
    (small: List.All (n => n < 256) numbers):
    (Bytes.fromNats numbers).toNats = numbers :=
  match numbers, small with
    | [], _ => byComputing
    | [n, ..rest], (small, others) => rewrite Byte.valueWrap n small, Bytes.toNatsFromNats rest others

--| Making bytes of a run's own numbers gives the run back.
theorem Bytes.fromNatsToNats ∀ (bytes: Bytes): Bytes.fromNats bytes.toNats = bytes :=
  Bytes.toListInjective _ _
    (calc List.map (List.map bytes.toList (.value)) Byte.wrap
      _ = List.map bytes.toList (byte => Byte.wrap byte.value) := List.mapMap bytes.toList Byte.wrap (.value)
      _ = List.map bytes.toList (byte => byte) := List.mapCong bytes.toList _ _ Byte.wrapValue
      _ = bytes.toList := List.mapId bytes.toList)

--| The numbers of a list of bytes are all under 256.
theorem Byte.valuesSmall ∀ (bytes: List Byte): List.All (n => n < 256) (List.map bytes (.value)) := match bytes with
  | [] => byComputing
  | [byte, ..rest] => (byte.small, Byte.valuesSmall rest)

--| Every number of a run of bytes is under 256.
theorem Bytes.toNatsSmall ∀ (bytes: Bytes): List.All (n => n < 256) bytes.toNats := Byte.valuesSmall bytes.toList

--| No bytes.
def Bytes.empty: Bytes := { toList = [] }

--| The lists one after another.
@[allow "fold"] -- the native of `Bytes.concat` is pinned to it as it is
def Bytes.concatLists: (pieces: List Bytes) → List Byte
  | [] => []
  | [piece, ..pieces] => List.append piece.toList (Bytes.concatLists pieces)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The pieces one after another: one buffer of the total length, each byte
--| copied once. How a response is built from its parts.
def Bytes.concat (pieces: List Bytes): Bytes := { toList = Bytes.concatLists pieces }

-- Reading

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The number of bytes. O(1) when run.
def Bytes.length (bytes: Bytes): Nat := List.length bytes.toList

--| Whether there are no bytes.
def Bytes.isEmpty (bytes: Bytes): Bool := bytes.length == 0

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The byte at `index`, counting from 0, or `None` past the end. O(1) when run.
def Bytes.get (bytes: Bytes) (index: Nat): Option Byte := List.get bytes.toList index

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The first `count` bytes (all of them if there are fewer). O(1) when run:
--| the piece shares the buffer.
def Bytes.take (bytes: Bytes) (count: Nat): Bytes := { toList = List.take bytes.toList count }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The bytes after the first `count` (none if there are fewer). O(1) when
--| run: the piece shares the buffer.
def Bytes.drop (bytes: Bytes) (count: Nat): Bytes := { toList = List.drop bytes.toList count }

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The bytes from position `from` up to, not including, `to`. It stops at
--| the end, and is empty when `to ≤ from`. O(1) when run: the piece shares
--| the buffer.
def Bytes.slice (bytes: Bytes) (from to: Nat): Bytes := bytes.drop from |> .take (to - from)

--| The first `count` bytes and the rest. O(1) when run.
def Bytes.splitAt (bytes: Bytes) (count: Nat): (Bytes, Bytes) := (bytes.take count, bytes.drop count)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| The first byte and the rest, or `None` when there are none. O(1) when
--| run: what a reader's loop steps with.
def Bytes.uncons (bytes: Bytes): Option (Byte, Bytes) := match bytes.toList with
  | [] => None
  | [first, ..rest] => Some (first, { toList = rest })

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
--| Whether `bytes` begins with `prefix`: `line.startsWith "GET ".utf8`.
def Bytes.startsWith (bytes prefix: Bytes): Bool := List.startsWith bytes.toList prefix.toList

--| Where `wanted` first begins in `bytes`, counting `bytes` itself as
--| starting at position `at`.
def Bytes.findIn (wanted: List Byte): (at: Nat) → (bytes: List Byte) → Option Nat
  | at, [] => if wanted.isEmpty then Some at else None
  | at, [first, ..rest] => if List.startsWith [first, ..rest] wanted then Some at else Bytes.findIn wanted (at + 1) rest

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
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
def Bytes.map (bytes: Bytes) (change: Byte → Byte): Bytes := { toList = List.map bytes.toList change }

--| The bytes folded from the left: `step` takes the result so far and the
--| next byte. `bytes.foldLeft 0 (sum byte => sum + byte.value)`.
def Bytes.foldLeft (bytes: Bytes) (initial: a) (step: a → Byte → a): a := bytes.toList.foldLeft initial step

-- Text

--| The UTF-8 encoding of a character, as bytes: one to four.
def Char.utf8Bytes (char: Char): List Byte := List.map (Char.utf8 char) Byte.wrap

--| The UTF-8 encodings of the characters, one after another.
@[allow "fold"] -- the proofs go down the list with it
def Bytes.encodeUtf8: (chars: List Char) → List Byte
  | [] => []
  | [char, ..chars] => List.append (Char.utf8Bytes char) (Bytes.encodeUtf8 chars)

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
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

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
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

-- Has a native, pinned by hash: read docs/natives.md before changing this or what it uses.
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
