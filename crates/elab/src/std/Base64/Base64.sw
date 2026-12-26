--| `Base64`: bytes as text in 64 letters, and back (RFC 4648), in its two
--| forms.
--|
--|   import Std (Base64, Bytes, Text)
--|
--|   test "there and back" :=
--|     Base64.encode "Hi?>".utf8 == "SGk/Pg=="
--|       ∧ Base64.decode "SGk/Pg==" == Some "Hi?>".utf8
--|       ∧ Base64.encodeUrl "Hi?>".utf8 == "SGk_Pg"
--|       ∧ Base64.decodeUrl "SGk_Pg" == Some "Hi?>".utf8
--|
--| - [`Base64.encode`] and [`Base64.decode`] are the standard form (§4): the
--|   letters `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`, padded with `=` to a
--|   multiple of four.
--| - [`Base64.encodeUrl`] and [`Base64.decodeUrl`] are the form for links,
--|   file names and tokens (§5, "base64url"): `-` and `_` in place of `+` and
--|   `/`, and **no padding**, neither written nor read, as a JSON Web Token
--|   has it (RFC 7515 §2).
--|
--| Decoding what was encoded gives the bytes back, whatever they are
--| ([`Base64.decodeEncode`], [`Base64.decodeUrlEncodeUrl`]), and no other
--| text gives them ([`Base64.encodeDecode`], [`Base64.encodeUrlDecodeUrl`]).
--| So both decoders refuse a letter of the other form, a space or line end,
--| padding where the form has none, none where it has some, and a last letter
--| with bits set that no byte uses (RFC 4648 §3.5).
-- https://www.rfc-editor.org/rfc/rfc4648; docs/proposals/service-crypto.md §6.

import Base64.Alphabet (Standard, UrlSafe)

--| The two alphabets of RFC 4648. `Standard` (§4) ends in `+` and `/` and is
--| padded with `=`; `UrlSafe` (§5) ends in `-` and `_` and has no padding
--| here.
type Base64.Alphabet = | Standard | UrlSafe

--| The letter for a number under 64, as its ASCII code (RFC 4648, tables 1
--| and 2).
def Base64.letter (alphabet: Base64.Alphabet) (six: Nat): Nat :=
  if six < 26 then 65 + six
  else if six < 52 then 97 + (six - 26)
  else if six < 62 then 48 + (six - 52)
  else
    match alphabet with
      | Standard => if six == 62 then 43 else 47
      | UrlSafe => if six == 62 then 45 else 95

--| The number a letter stands for, from its ASCII code.
def Base64.value (alphabet: Base64.Alphabet) (code: Nat): Option Nat :=
  if 65 ≤ code ∧ code ≤ 90 then Some (code - 65)
  else if 97 ≤ code ∧ code ≤ 122 then Some (code - 97 + 26)
  else if 48 ≤ code ∧ code ≤ 57 then Some (code - 48 + 52)
  else
    match alphabet with
      | Standard =>
        if code == 43 then Some 62
        else if code == 47 then Some 63
        else None
      | UrlSafe =>
        if code == 45 then Some 62
        else if code == 95 then Some 63
        else None

--| The letters' codes for bytes, three bytes to four letters. A last group of
--| one or two bytes is two or three letters, which `Standard` pads to four
--| with `=` (61).
def Base64.encodeCodes (alphabet: Base64.Alphabet): (bytes: List Nat) → List Nat
  | [] => []
  | [a] =>
    let letters := [Base64.letter alphabet (a / 4), Base64.letter alphabet (a % 4 * 16)]
    match alphabet with
      | Standard => letters ++ [61, 61]
      | UrlSafe => letters
  | [a, b] =>
    let letters := [
      Base64.letter alphabet (a / 4),
      Base64.letter alphabet (a % 4 * 16 + b / 16),
      Base64.letter alphabet (b % 16 * 4)
    ]
    match alphabet with
      | Standard => letters ++ [61]
      | UrlSafe => letters
  | [a, b, c, ..rest] => [
    Base64.letter alphabet (a / 4),
    Base64.letter alphabet (a % 4 * 16 + b / 16),
    Base64.letter alphabet (b % 16 * 4 + c / 64),
    Base64.letter alphabet (c % 64),
    ..Base64.encodeCodes alphabet rest
  ]

--| The one byte of a last group's two letters. The four bits it doesn't use
--| must be zero.
def Base64.lastByte (alphabet: Base64.Alphabet) (a b: Nat): Option (List Nat) :=
  match (Base64.value alphabet a, Base64.value alphabet b) with
    | (Some w, Some x) => if x % 16 == 0 then Some [w * 4 + x / 16] else None
    | _ => None

--| The two bytes of a last group's three letters. The two bits they don't use
--| must be zero.
def Base64.lastTwoBytes (alphabet: Base64.Alphabet) (a b c: Nat): Option (List Nat) :=
  match (Base64.value alphabet a, Base64.value alphabet b, Base64.value alphabet c) with
    | (Some w, Some x, Some y) => if y % 4 == 0 then Some [w * 4 + x / 16, x % 16 * 16 + y / 4] else None
    | _ => None

--| The bytes of a last group that ends in padding, which only `Standard` has.
def Base64.lastPadded (alphabet: Base64.Alphabet) (a b c d: Nat): Option (List Nat) := match alphabet with
  | Standard =>
    if d == 61 then (if c == 61 then Base64.lastByte Standard a b else Base64.lastTwoBytes Standard a b c) else None
  | UrlSafe => None

--| The bytes of letters' codes, four letters to three bytes, and one or two
--| bytes from a last group that is shorter or padded, as the alphabet has it.
def Base64.decodeCodes: (alphabet: Base64.Alphabet) → (codes: List Nat) → Option (List Nat)
  | _, [] => Some []
  | UrlSafe, [a, b] => Base64.lastByte UrlSafe a b
  | UrlSafe, [a, b, c] => Base64.lastTwoBytes UrlSafe a b c
  | alphabet, [a, b, c, d, ..rest] =>
    match (Base64.value alphabet a, Base64.value alphabet b, Base64.value alphabet c, Base64.value alphabet d) with
      | (Some w, Some x, Some y, Some z) =>
        (Base64.decodeCodes alphabet rest).map (bytes => [w * 4 + x / 16, x % 16 * 16 + y / 4, y % 4 * 64 + z, ..bytes])
      | _ => if rest.isEmpty then Base64.lastPadded alphabet a b c d else None
  | _, _ => None

--| The bytes as text in this alphabet: [`Base64.encode`] and
--| [`Base64.encodeUrl`].
def Base64.write (alphabet: Base64.Alphabet) (bytes: Bytes): Text :=
  (Bytes.fromNats (Base64.encodeCodes alphabet bytes.toNats)).toTextLossy

--| The bytes that text in this alphabet stands for: [`Base64.decode`] and
--| [`Base64.decodeUrl`].
def Base64.read (alphabet: Base64.Alphabet) (text: Text): Option Bytes :=
  (Base64.decodeCodes alphabet text.utf8.toNats).map Bytes.fromNats

--| The bytes as base64 text, padded with `=` to a multiple of four letters.
def Base64.encode (bytes: Bytes): Text := Base64.write Standard bytes

--| The bytes that base64 text stands for, or `None` if it isn't what
--| [`Base64.encode`] gives for some bytes: a letter outside the alphabet
--| (spaces and line ends too), a length that isn't a multiple of four,
--| padding missing or misplaced, or stray bits in a padded group.
def Base64.decode (text: Text): Option Bytes := Base64.read Standard text

--| The bytes as base64url text, for a link, a file name or a token: `-` and
--| `_` in place of `+` and `/`, and no `=` at the end.
def Base64.encodeUrl (bytes: Bytes): Text := Base64.write UrlSafe bytes

--| The bytes that base64url text stands for, or `None` if it isn't what
--| [`Base64.encodeUrl`] gives for some bytes. Text with `=` at its end is
--| refused too: for a sender that pads, take the padding off first.
def Base64.decodeUrl (text: Text): Option Bytes := Base64.read UrlSafe text

-- Decoding undoes encoding

--| Each of the 64 letters stands for its own number.
theorem Base64.lettersRead ∀ (alphabet: Base64.Alphabet):
    (List.range 0 64).all (six => Base64.value alphabet (Base64.letter alphabet six) == Some six) = True :=
  match alphabet with | Standard | UrlSafe => byComputing

--| A number's letter stands for that number.
theorem Base64.valueLetter ∀ (alphabet: Base64.Alphabet) (six: Nat)
    (small: six < 64):
    Base64.value alphabet (Base64.letter alphabet six) = Some six :=
  (List.allRangeElim
    (six => Base64.value alphabet (Base64.letter alphabet six) == Some six)
    64
    0
    (Base64.lettersRead alphabet)
    six
    arithmetic
    arithmetic).read

--| No letter is the padding, `=`.
theorem Base64.letterNotPad ∀ (alphabet: Base64.Alphabet) (six: Nat): (Base64.letter alphabet six == 61) = False :=
  cases then arithmetic

--| Every letter is ASCII.
theorem Base64.letterAscii ∀ (alphabet: Base64.Alphabet) (six: Nat): Base64.letter alphabet six < 128 :=
  cases then arithmetic

--| Four letters are three bytes in front of what the rest decodes to.
theorem Base64.decodeCodesGroup ∀ (alphabet: Base64.Alphabet) (w x y z: Nat) (rest: List Nat)
    (first: w < 64)
    (second: x < 64)
    (third: y < 64)
    (fourth: z < 64):
    Base64.decodeCodes alphabet [
      Base64.letter alphabet w,
      Base64.letter alphabet x,
      Base64.letter alphabet y,
      Base64.letter alphabet z,
      ..rest
    ]
      = (Base64.decodeCodes alphabet rest).map (bytes =>
        [w * 4 + x / 16, x % 16 * 16 + y / 4, y % 4 * 64 + z, ..bytes]) :=
  match alphabet with
    | Standard | UrlSafe =>
      rewrite Base64.valueLetter _ w first,
          Base64.valueLetter _ x second,
          Base64.valueLetter _ y third,
          Base64.valueLetter _ z fourth

--| The letters of a last byte decode to it.
theorem Base64.lastByteLetters ∀ (alphabet: Base64.Alphabet) (a: Nat)
    (small: a < 256):
    Base64.lastByte alphabet (Base64.letter alphabet (a / 4)) (Base64.letter alphabet (a % 4 * 16)) = Some [a] :=
  let first: a / 4 < 64 := arithmetic
  let second: a % 4 * 16 < 64 := arithmetic
  let clear: (a % 4 * 16 % 16 == 0) = True := arithmetic
  let whole: a / 4 * 4 + a % 4 * 16 / 16 = a := arithmetic
  rewrite Base64.valueLetter alphabet _ first, Base64.valueLetter alphabet _ second, clear, whole

--| The letters of a last two bytes decode to them.
theorem Base64.lastTwoBytesLetters ∀ (alphabet: Base64.Alphabet) (a b: Nat)
    (smallA: a < 256)
    (smallB: b < 256):
    Base64.lastTwoBytes alphabet
      (Base64.letter alphabet (a / 4))
      (Base64.letter alphabet (a % 4 * 16 + b / 16))
      (Base64.letter alphabet (b % 16 * 4))
      = Some [a, b] :=
  let first: a / 4 < 64 := arithmetic
  let second: a % 4 * 16 + b / 16 < 64 := arithmetic
  let third: b % 16 * 4 < 64 := arithmetic
  let clear: (b % 16 * 4 % 4 == 0) = True := arithmetic
  let one: a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a := arithmetic
  let two: (a % 4 * 16 + b / 16) % 16 * 16 + b % 16 * 4 / 4 = b := arithmetic
  rewrite Base64.valueLetter alphabet _ first,
      Base64.valueLetter alphabet _ second,
      Base64.valueLetter alphabet _ third,
      clear,
      one,
      two

--| Decoding the letters of some bytes gives the bytes back. By threes: each
--| group's letters are numbers under 64, so they read as those numbers, and
--| the pieces of a byte in two of them add up to it.
theorem Base64.decodeEncodeCodes ∀ (alphabet: Base64.Alphabet) (bytes: List Nat)
    (small: List.All (n => n < 256) bytes):
    Base64.decodeCodes alphabet (Base64.encodeCodes alphabet bytes) = Some bytes :=
  match bytes, small with
    | [], _ => cases alphabet
    | [a], (ha, _) =>
      match alphabet with
        | Standard =>
          let first: a / 4 < 64 := arithmetic
          let second: a % 4 * 16 < 64 := arithmetic
          rewrite Base64.valueLetter Standard _ first, Base64.valueLetter Standard _ second then
            Base64.lastByteLetters Standard a ha
        | UrlSafe => Base64.lastByteLetters UrlSafe a ha
    | [a, b], (ha, hb, _) =>
      match alphabet with
        | Standard =>
          let first: a / 4 < 64 := arithmetic
          let second: a % 4 * 16 + b / 16 < 64 := arithmetic
          let third: b % 16 * 4 < 64 := arithmetic
          rewrite Base64.valueLetter Standard _ first,
              Base64.valueLetter Standard _ second,
              Base64.valueLetter Standard _ third,
              Base64.letterNotPad Standard (b % 16 * 4) then
            Base64.lastTwoBytesLetters Standard a b ha hb
        | UrlSafe => Base64.lastTwoBytesLetters UrlSafe a b ha hb
    | [a, b, c, ..rest], (ha, hb, hc, small) =>
      let first: a / 4 < 64 := arithmetic
      let second: a % 4 * 16 + b / 16 < 64 := arithmetic
      let third: b % 16 * 4 + c / 64 < 64 := arithmetic
      let fourth: c % 64 < 64 := arithmetic
      let one: a / 4 * 4 + (a % 4 * 16 + b / 16) / 16 = a := arithmetic
      let two: (a % 4 * 16 + b / 16) % 16 * 16 + (b % 16 * 4 + c / 64) / 4 = b := arithmetic
      let three: (b % 16 * 4 + c / 64) % 4 * 64 + c % 64 = c := arithmetic
      rewrite Base64.decodeCodesGroup alphabet _ _ _ _ (Base64.encodeCodes alphabet rest) first second third fourth,
          Base64.decodeEncodeCodes alphabet rest small,
          one,
          two,
          three

--| Everything [`Base64.encodeCodes`] writes is ASCII, the padding too.
theorem Base64.encodeCodesAscii ∀ (alphabet: Base64.Alphabet) (bytes: List Nat):
    List.All (code => code < 128) (Base64.encodeCodes alphabet bytes) :=
  match bytes with
    | [] => byComputing
    | [a] =>
      match alphabet with
        | Standard => (Base64.letterAscii _ _, Base64.letterAscii _ _, byComputing, byComputing, byComputing)
        | UrlSafe => (Base64.letterAscii _ _, Base64.letterAscii _ _, byComputing)
    | [a, b] =>
      match alphabet with
        | Standard => (Base64.letterAscii _ _, Base64.letterAscii _ _, Base64.letterAscii _ _, byComputing, byComputing)
        | UrlSafe => (Base64.letterAscii _ _, Base64.letterAscii _ _, Base64.letterAscii _ _, byComputing)
    | [a, b, c, ..rest] => (
      Base64.letterAscii _ _,
      Base64.letterAscii _ _,
      Base64.letterAscii _ _,
      Base64.letterAscii _ _,
      Base64.encodeCodesAscii alphabet rest
    )

--| Reading what was written in an alphabet gives the bytes back.
theorem Base64.readWrite ∀ (alphabet: Base64.Alphabet) (bytes: Bytes):
    Base64.read alphabet (Base64.write alphabet bytes) = Some bytes :=
  let codes := Base64.encodeCodes alphabet bytes.toNats
  let ascii := Base64.encodeCodesAscii alphabet bytes.toNats
  let small: List.All (code => code < 256) codes :=
    List.allImplies (code => code < 128) (code => code < 256) (code under => arithmetic) codes ascii
  rewrite Bytes.utf8ToTextLossyAscii codes ascii,
      Bytes.toNatsFromNats codes small,
      Base64.decodeEncodeCodes alphabet bytes.toNats (Bytes.toNatsSmall bytes),
      Bytes.fromNatsToNats bytes

--| Decoding what was encoded gives the bytes back.
theorem Base64.decodeEncode ∀ (bytes: Bytes): Base64.decode (Base64.encode bytes) = Some bytes :=
  Base64.readWrite Standard bytes

--| Codes that start with a space's, 32, stand for no bytes.
theorem Base64.decodeCodesSpace ∀ (codes: List Nat): Base64.decodeCodes Standard [32, ..codes] = None :=
  match codes with
    | [] | [_] | [_, _] => byComputing
    | [b, c, d, ..rest] =>
      match rest.isEmpty, d == 61, c == 61 with
        | True | False, True | False, True | False => byComputing

--| Text that decodes has no space at its start, so taking off those there
--| might be leaves it as it is.
theorem Base64.decodedNotSpaced ∀ (text: Text) (bytes: Bytes)
    (read: Base64.decode text = Some bytes):
    text.toList.dropWhile (== ' ') = text.toList :=
  match text, read with
    | MkText [], _ => byComputing
    | MkText [c, ..cs], read =>
      match space: c == ' ' with
        | False => byComputing
        | True =>
          let spaced := Eq.cong (first => Base64.decode (MkText [first, ..cs])) (DecEq.sound space)
          let none: Base64.decode (Text.fromList [' ', ..cs]) = None :=
            rewrite Base64.decodeCodesSpace (Text.fromList cs).utf8.toNats
          (Option.noneNotSome bytes (Eq.trans (Eq.trans spaced none).flipped read)).impossible

--| Decoding what was encoded for a link gives the bytes back.
theorem Base64.decodeUrlEncodeUrl ∀ (bytes: Bytes): Base64.decodeUrl (Base64.encodeUrl bytes) = Some bytes :=
  Base64.readWrite UrlSafe bytes

-- Encoding undoes decoding: only one text decodes to given bytes

--| Whether a code that is a letter is its number's own letter.
def Base64.valueKept (alphabet: Base64.Alphabet) (code: Nat): Bool := match Base64.value alphabet code with
  | Some six => Base64.letter alphabet six == code ∧ six < 64
  | None => True

--| Every ASCII letter is its number's own letter.
theorem Base64.valuesKept ∀ (alphabet: Base64.Alphabet): (List.range 0 128).all (Base64.valueKept alphabet) = True :=
  match alphabet with | Standard | UrlSafe => byComputing

--| A code that stands for a number is the letter of that number, which is
--| under 64.
theorem Base64.letterValue ∀ (alphabet: Base64.Alphabet) (code six: Nat)
    (reads: Base64.value alphabet code = Some six):
    Base64.letter alphabet six = code ∧ six < 64 :=
  let small: code < 128 :=
    (match high: Nat.leq 128 code with
      | True => cases then arithmetic
      | False => arithmetic)
  let checked: Base64.valueKept alphabet code = True :=
    List.allRangeElim (Base64.valueKept alphabet) 128 0 (Base64.valuesKept alphabet) code arithmetic arithmetic
  let kept: (Base64.letter alphabet six == code ∧ six < 64) = True := rewrite reads at checked
  (kept.left.read, kept.right)

--| Two letters that decode to a last byte are the letters written for it.
theorem Base64.lastByteWritten ∀ (alphabet: Base64.Alphabet) (a b: Nat) (bytes: List Nat)
    (reads: Base64.lastByte alphabet a b = Some bytes):
    ∃ (byte: Nat) => bytes = [byte]
      ∧ byte < 256
      ∧ Base64.letter alphabet (byte / 4) = a
      ∧ Base64.letter alphabet (byte % 4 * 16) = b :=
  match va: Base64.value alphabet a, vb: Base64.value alphabet b with
    | Some w, Some x =>
      match clear: x % 16 == 0 with
        | True =>
          let (wa, wsmall) := Base64.letterValue alphabet a w va
          let (xb, xsmall) := Base64.letterValue alphabet b x vb
          let first: (w * 4 + x / 16) / 4 = w := arithmetic
          let second: (w * 4 + x / 16) % 4 * 16 = x := arithmetic
          let small: w * 4 + x / 16 < 256 := arithmetic
          Witness (w * 4 + x / 16) (
            (Option.someInjective reads).flipped,
            small,
            rewrite first then wa,
            rewrite second then xb
          )

--| Three letters that decode to a last two bytes are the letters written for
--| them.
theorem Base64.lastTwoBytesWritten ∀ (alphabet: Base64.Alphabet) (a b c: Nat) (bytes: List Nat)
    (reads: Base64.lastTwoBytes alphabet a b c = Some bytes):
    ∃ (one two: Nat) => bytes = [one, two]
      ∧ one < 256
      ∧ two < 256
      ∧ Base64.letter alphabet (one / 4) = a
      ∧ Base64.letter alphabet (one % 4 * 16 + two / 16) = b
      ∧ Base64.letter alphabet (two % 16 * 4) = c :=
  match va: Base64.value alphabet a, vb: Base64.value alphabet b, vc: Base64.value alphabet c with
    | Some w, Some x, Some y =>
      match clear: y % 4 == 0 with
        | True =>
          let (wa, wsmall) := Base64.letterValue alphabet a w va
          let (xb, xsmall) := Base64.letterValue alphabet b x vb
          let (yc, ysmall) := Base64.letterValue alphabet c y vc
          let one := w * 4 + x / 16
          let two := x % 16 * 16 + y / 4
          let first: one / 4 = w := arithmetic
          let second: one % 4 * 16 + two / 16 = x := arithmetic
          let third: two % 16 * 4 = y := arithmetic
          let smallOne: one < 256 := arithmetic
          let smallTwo: two < 256 := arithmetic
          Witness one
            (Witness two (
              (Option.someInjective reads).flipped,
              smallOne,
              smallTwo,
              rewrite first then wa,
              rewrite second then xb,
              rewrite third then yc
            ))

--| A padded group that decodes is what is written for its bytes.
theorem Base64.lastPaddedWritten ∀ (alphabet: Base64.Alphabet) (a b c d: Nat) (bytes: List Nat)
    (reads: Base64.lastPadded alphabet a b c d = Some bytes):
    Base64.encodeCodes alphabet bytes = [a, b, c, d] ∧ List.All (n => n < 256) bytes :=
  match alphabet with
    | Standard =>
      match pad: d == 61 with
        | True =>
          match both: c == 61 with
            | True =>
              let (byte, same, small, first, second) := Base64.lastByteWritten Standard a b bytes reads
              rewrite same, first, second, pad.read, both.read then (byComputing, small, byComputing)
            | False =>
              let (one, two, same, smallOne, smallTwo, first, second, third) :=
                Base64.lastTwoBytesWritten Standard a b c bytes reads
              rewrite same, first, second, third, pad.read then (byComputing, smallOne, smallTwo, byComputing)

--| Letters that decode are what is written for the bytes they decode to. By
--| fours: a letter that reads is its number's own, and the bits a last group
--| doesn't use were checked to be zero, so nothing in the letters is lost.
theorem Base64.encodeDecodeCodes ∀ (alphabet: Base64.Alphabet) (codes bytes: List Nat)
    (reads: Base64.decodeCodes alphabet codes = Some bytes):
    Base64.encodeCodes alphabet bytes = codes ∧ List.All (n => n < 256) bytes :=
  match alphabet, codes with
    | _, [] => rewrite <- Option.someInjective reads then (byComputing, byComputing)
    | UrlSafe, [a, b] =>
      let (byte, same, small, first, second) := Base64.lastByteWritten UrlSafe a b bytes reads
      rewrite repeatedly [same, first, second, small]
    | UrlSafe, [a, b, c] =>
      let (one, two, same, smallOne, smallTwo, first, second, third) :=
        Base64.lastTwoBytesWritten UrlSafe a b c bytes reads
      rewrite repeatedly [same, first, second, third, smallOne, smallTwo]
    | alphabet, [a, b, c, d, ..rest] =>
      match va: Base64.value alphabet a, vb: Base64.value alphabet b, vc: Base64.value alphabet c, vd: Base64.value
          alphabet d with
        | Some w, Some x, Some y, Some z =>
          match more: Base64.decodeCodes alphabet rest with
            | Some after =>
              let (wa, wsmall) := Base64.letterValue alphabet a w va
              let (xb, xsmall) := Base64.letterValue alphabet b x vb
              let (yc, ysmall) := Base64.letterValue alphabet c y vc
              let (zd, zsmall) := Base64.letterValue alphabet d z vd
              let (written, small) := Base64.encodeDecodeCodes alphabet rest after more
              let one := w * 4 + x / 16
              let two := x % 16 * 16 + y / 4
              let three := y % 4 * 64 + z
              let first: one / 4 = w := arithmetic
              let second: one % 4 * 16 + two / 16 = x := arithmetic
              let third: two % 16 * 4 + three / 64 = y := arithmetic
              let fourth: three % 64 = z := arithmetic
              let smallOne: one < 256 := arithmetic
              let smallTwo: two < 256 := arithmetic
              let smallThree: three < 256 := arithmetic
              rewrite <- Option.someInjective reads then
                Both (rewrite fourth, third, second, first, wa, xb, yc, zd, written) (
                  smallOne,
                  smallTwo,
                  smallThree,
                  small
                )
        | _, _, _, _ =>
          match rest with
            | [] => Base64.lastPaddedWritten alphabet a b c d bytes reads

--| Text that reads in an alphabet is what is written for its bytes.
theorem Base64.writeRead ∀ (alphabet: Base64.Alphabet) (text: Text) (bytes: Bytes)
    (reads: Base64.read alphabet text = Some bytes):
    Base64.write alphabet bytes = text :=
  match found: Base64.decodeCodes alphabet text.utf8.toNats with
    | Some numbers =>
      let (written, small) := Base64.encodeDecodeCodes alphabet text.utf8.toNats numbers found
      rewrite <- Option.someInjective reads,
          Bytes.toNatsFromNats numbers small,
          written,
          Bytes.fromNatsToNats text.utf8,
          Bytes.utf8LossyRoundTrip text

--| Text that decodes is what [`Base64.encode`] gives for its bytes, so no two
--| texts decode to the same bytes.
theorem Base64.encodeDecode ∀ (text: Text) (bytes: Bytes)
    (reads: Base64.decode text = Some bytes):
    Base64.encode bytes = text :=
  Base64.writeRead Standard text bytes reads

--| Text that decodes is what [`Base64.encodeUrl`] gives for its bytes, so no
--| two texts decode to the same bytes: a token's signature can be written in
--| one way only.
theorem Base64.encodeUrlDecodeUrl ∀ (text: Text) (bytes: Bytes)
    (reads: Base64.decodeUrl text = Some bytes):
    Base64.encodeUrl bytes = text :=
  Base64.writeRead UrlSafe text bytes reads

-- RFC 4648 §10's test vectors.
test "Base64.encode: the RFC's vectors" :=
  ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (text => Base64.encode text.utf8)
    == ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"]

test "Base64.decode: the RFC's vectors, and every byte there and back" :=
  ["", "Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy"].map Base64.decode
    == ["", "f", "fo", "foo", "foob", "fooba", "foobar"].map (text => Some text.utf8)
    ∧ (
      let all := Bytes.fromNats (List.range 0 256)
      Base64.decode (Base64.encode all) == Some all
        ∧ Base64.decode (Base64.encode (all.drop 1)) == Some (all.drop 1)
        ∧ Base64.decode (Base64.encode (all.drop 2)) == Some (all.drop 2))

test "Base64.decode: only what encode gives is read" :=
  ["Zg", "Zg=", "Zh==", "Zm9=", "Z===", "Zg==Zg==", "Zm9v\n", "Zm 9v", "Zm9-", "=", "Zg=v"].map Base64.decode
    == List.replicate 11 None

test "Base64.encodeUrl: the RFC's vectors, without their padding" :=
  let texts := ["", "f", "fo", "foo", "foob", "fooba", "foobar"]
  let encoded := ["", "Zg", "Zm8", "Zm9v", "Zm9vYg", "Zm9vYmE", "Zm9vYmFy"]
  texts.map (text => Base64.encodeUrl text.utf8) == encoded
    ∧ encoded.map Base64.decodeUrl == texts.map (text => Some text.utf8)

test "Base64: the last two letters of each alphabet" :=
  let bytes := Bytes.fromNats [251, 239, 255]
  Base64.encode bytes == "++//"
    ∧ Base64.encodeUrl bytes == "--__"
    ∧ Base64.decode "++//" == Some bytes
    ∧ Base64.decodeUrl "--__" == Some bytes

test "Base64.decodeUrl: only what encodeUrl gives is read" :=
  ["Z", "Zg==", "Zg=", "Zm8=", "Zh", "Zm9", "Zm9vY", "Zm9+", "Zm9/", "Zm9v\n", "Zm 9v", "=", "Zm9vé"].map
      Base64.decodeUrl
    == List.replicate 13 None
