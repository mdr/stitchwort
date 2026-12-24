--| `Base64`: bytes as text in 64 letters, and back (RFC 4648 §4, the
--| standard alphabet `A`-`Z`, `a`-`z`, `0`-`9`, `+`, `/`, with `=` padding).
--|
--|   import Std (Base64, Bytes, Text)
--|
--|   test "there and back" :=
--|     Base64.encode "Hi!".utf8 == "SGkh" ∧ Base64.decode "SGk=" == Some "Hi".utf8 ∧ Base64.decode "SGk" == None
--|
--| [`Base64.decode`] is strict: only text [`Base64.encode`] could have made
--| is read, so each run of bytes has one text. The alphabet of URLs and
--| tokens (`-` and `_`, RFC 4648 §5) isn't here yet.
-- https://www.rfc-editor.org/rfc/rfc4648; docs/proposals/service-crypto.md §6.

--| The letter for a number under 64, as its ASCII code (RFC 4648, table 1).
def Base64.letter (six: Nat): Nat :=
  if six < 26 then 65 + six
  else if six < 52 then 97 + (six - 26)
  else if six < 62 then 48 + (six - 52)
  else if six == 62 then 43
  else 47

--| The number a letter stands for, from its ASCII code.
def Base64.value (code: Nat): Option Nat :=
  if 65 ≤ code ∧ code ≤ 90 then Some (code - 65)
  else if 97 ≤ code ∧ code ≤ 122 then Some (code - 97 + 26)
  else if 48 ≤ code ∧ code ≤ 57 then Some (code - 48 + 52)
  else if code == 43 then Some 62
  else if code == 47 then Some 63
  else None

--| The letters' codes for bytes, three bytes to four letters; a last group
--| of one or two bytes is padded with `=` (61).
def Base64.encodeCodes: (bytes: List Nat) → List Nat
  | [] => []
  | [a] => [Base64.letter (a / 4), Base64.letter (a % 4 * 16), 61, 61]
  | [a, b] => [Base64.letter (a / 4), Base64.letter (a % 4 * 16 + b / 16), Base64.letter (b % 16 * 4), 61]
  | [a, b, c, ..rest] => [
    Base64.letter (a / 4),
    Base64.letter (a % 4 * 16 + b / 16),
    Base64.letter (b % 16 * 4 + c / 64),
    Base64.letter (c % 64),
    ..Base64.encodeCodes rest
  ]

--| The bytes as base64 text, padded to a multiple of four letters.
def Base64.encode (bytes: Bytes): Text := (Bytes.fromNats (Base64.encodeCodes bytes.toNats)).toTextLossy

--| The bytes of letters' codes, four letters to three bytes. Padding may
--| end only the last group, and the bits a padded group doesn't use must be
--| zero.
def Base64.decodeCodes: (codes: List Nat) → Option (List Nat)
  | [] => Some []
  | [a, b, 61, 61] =>
    match (Base64.value a, Base64.value b) with
      | (Some w, Some x) => if x % 16 == 0 then Some [w * 4 + x / 16] else None
      | _ => None
  | [a, b, c, 61] =>
    match (Base64.value a, Base64.value b, Base64.value c) with
      | (Some w, Some x, Some y) => if y % 4 == 0 then Some [w * 4 + x / 16, x % 16 * 16 + y / 4] else None
      | _ => None
  | [a, b, c, d, ..rest] =>
    match (Base64.value a, Base64.value b, Base64.value c, Base64.value d) with
      | (Some w, Some x, Some y, Some z) =>
        (Base64.decodeCodes rest).map (bytes => [w * 4 + x / 16, x % 16 * 16 + y / 4, y % 4 * 64 + z, ..bytes])
      | _ => None
  | _ => None

--| The bytes that base64 text stands for, or `None` if it isn't what
--| [`Base64.encode`] gives for some bytes: a letter outside the alphabet
--| (spaces and line ends too), a length that isn't a multiple of four,
--| padding missing or misplaced, or stray bits in a padded group.
def Base64.decode (text: Text): Option Bytes := (Base64.decodeCodes text.utf8.toNats).map Bytes.fromNats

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
