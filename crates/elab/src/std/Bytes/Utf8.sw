--| The law of [`Text.utf8`] and [`Bytes.toText`]: a text's UTF-8 reads back
--| as that text ([`Bytes.utf8RoundTrip`]), with the lemmas it is built from.
-- A file of its own, so that programs using `Bytes` don't check these
-- proofs.

--| A character's code is at most U+10FFFF.
theorem Char.toNatLe ∀ (char: Char): char.toNat ≤ 1114111 := match char with | MkChar code valid => cases

--| [`Char.fromNat`]'s shape with the test a variable, so that it can be
--| split on.
def Char.fromTest (answer: Bool) (make: answer = True → Char): Option Char :=
  if holds: answer = True then Some (make holds) else None

theorem Char.fromTestTrue ∀ (answer: Bool) (make: answer = True → Char)
    (holds: answer = True):
    Char.fromTest answer make = Some (make holds) :=
  match answer, make, holds with
    | True, make, holds => byComputing
    | False, make, holds => cases

--| The character with a character's code is that character.
theorem Char.fromNatToNat ∀ (char: Char): Char.fromNat char.toNat = Some char := match char with
  | MkChar code valid => Char.fromTestTrue (Char.isScalar code) (holds => MkChar code holds) valid

--| A character in front of the decoded rest.
theorem Bytes.decodedToNat ∀ (char: Char) (chars: List Char):
    Bytes.decoded char.toNat (Some chars) = Some [char, ..chars] :=
  rewrite Char.fromNatToNat char

-- What the decoder does with a well-formed character of each length

theorem Bytes.decodeUtf8One ∀ (lead: Nat) (rest: List Nat)
    (ascii: lead < 128):
    Bytes.decodeUtf8 [lead, ..rest] = Bytes.decoded lead (Bytes.decodeUtf8 rest) :=
  rewrite ascii

theorem Bytes.decodeUtf8Two ∀ (lead second: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191)
    (from: 194 ≤ lead)
    (to: lead ≤ 223):
    Bytes.decodeUtf8 [lead, second, ..rest]
      = Bytes.decoded ((lead - 192) * 64 + (second - 128)) (Bytes.decodeUtf8 rest) :=
  rewrite notOne, secondFrom, secondTo, from, to

theorem Bytes.decodeUtf8Three ∀ (lead second third: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191)
    (notTwo: Nat.leq lead 223 = False)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191)
    (from: 224 ≤ lead)
    (to: lead ≤ 239)
    (shortest: 2048 ≤ (lead - 224) * 4096 + (second - 128) * 64 + (third - 128)):
    Bytes.decodeUtf8 [lead, second, third, ..rest]
      = Bytes.decoded ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128)) (Bytes.decodeUtf8 rest) :=
  let twoFrom: 194 ≤ lead := arithmetic
  rewrite notOne, secondFrom, secondTo, twoFrom, notTwo, thirdFrom, thirdTo, from, to, shortest

theorem Bytes.decodeUtf8Four ∀ (lead second third fourth: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191)
    (notTwo: Nat.leq lead 223 = False)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191)
    (notThree: Nat.leq lead 239 = False)
    (fourthFrom: 128 ≤ fourth)
    (fourthTo: fourth ≤ 191)
    (to: lead ≤ 244)
    (shortest: 65536 ≤ (lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128)):
    Bytes.decodeUtf8 [lead, second, third, fourth, ..rest]
      = Bytes.decoded
        ((lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128))
        (Bytes.decodeUtf8 rest) :=
  let twoFrom: 194 ≤ lead := arithmetic
  let threeFrom: 224 ≤ lead := arithmetic
  let from: 240 ≤ lead := arithmetic
  rewrite notOne,
      secondFrom,
      secondTo,
      twoFrom,
      notTwo,
      thirdFrom,
      thirdTo,
      threeFrom,
      notThree,
      fourthFrom,
      fourthTo,
      from,
      to,
      shortest

theorem Nat.div64Div64 ∀ (n: Nat): n / 64 / 64 = n / 4096 := arithmetic

theorem Nat.div4096Div64 ∀ (n: Nat): n / 4096 / 64 = n / 262144 := arithmetic

--| Decoding a character's UTF-8, with anything after it, gives the
--| character's code and goes on with what is after. One case for each
--| length of encoding: [`Char.utf8`]'s bytes are in the ranges the decoder
--| asks for, and its quotients and remainders by 64 add back up to the
--| code, which is too large for any shorter form.
theorem Bytes.decodeUtf8Char ∀ (char: Char) (rest: List Nat):
    Bytes.decodeUtf8 (List.append (Char.utf8 char) rest) = Bytes.decoded char.toNat (Bytes.decodeUtf8 rest) :=
  let top := Char.toNatLe char
  match char, top with
    | MkChar n valid, top =>
      let low := Nat.modLess n 64 (arithmetic)
      let middle := Nat.modLess (n / 64) 64 (arithmetic)
      let high := Nat.modLess (n / 4096) 64 (arithmetic)
      let split := Nat.divModEq n 64
      let splitMiddle := Nat.divModEq (n / 64) 64
      let splitHigh := Nat.divModEq (n / 4096) 64
      let twice := Nat.div64Div64 n
      let thrice := Nat.div4096Div64 n
      match one: Nat.leq n 127 with
        | True => Bytes.decodeUtf8One n rest (arithmetic)
        | False =>
          match two: Nat.leq n 2047 with
            | True =>
              calc Bytes.decodeUtf8 [192 + n / 64, 128 + n % 64, ..rest]
                _ = Bytes.decoded ((192 + n / 64 - 192) * 64 + (128 + n % 64 - 128)) (Bytes.decodeUtf8 rest) :=
                  Bytes.decodeUtf8Two
                    (192 + n / 64)
                    (128 + n % 64)
                    rest
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                _ = Bytes.decoded n (Bytes.decodeUtf8 rest) :=
                  rewrite (arithmetic: (192 + n / 64 - 192) * 64 + (128 + n % 64 - 128) = n)
            | False =>
              match three: Nat.leq n 65535 with
                | True =>
                  calc Bytes.decodeUtf8 [224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                    _ = Bytes.decoded
                        ((224 + n / 4096 - 224) * 4096 + (128 + n / 64 % 64 - 128) * 64 + (128 + n % 64 - 128))
                        (Bytes.decodeUtf8 rest) :=
                      Bytes.decodeUtf8Three
                        (224 + n / 4096)
                        (128 + n / 64 % 64)
                        (128 + n % 64)
                        rest
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                    _ = Bytes.decoded n (Bytes.decodeUtf8 rest) :=
                      rewrite (arithmetic: (224 + n / 4096 - 224) * 4096
                        + (128 + n / 64 % 64 - 128) * 64
                        + (128 + n % 64 - 128)
                        = n)
                | False =>
                  calc Bytes.decodeUtf8 [240 + n / 262144, 128 + n / 4096 % 64, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                    _ = Bytes.decoded
                        ((240 + n / 262144 - 240) * 262144
                          + (128 + n / 4096 % 64 - 128) * 4096
                          + (128 + n / 64 % 64 - 128) * 64
                          + (128 + n % 64 - 128))
                        (Bytes.decodeUtf8 rest) :=
                      Bytes.decodeUtf8Four
                        (240 + n / 262144)
                        (128 + n / 4096 % 64)
                        (128 + n / 64 % 64)
                        (128 + n % 64)
                        rest
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                        (arithmetic)
                    _ = Bytes.decoded n (Bytes.decodeUtf8 rest) :=
                      rewrite (arithmetic: (240 + n / 262144 - 240) * 262144
                        + (128 + n / 4096 % 64 - 128) * 4096
                        + (128 + n / 64 % 64 - 128) * 64
                        + (128 + n % 64 - 128)
                        = n)

-- The bytes of a character's UTF-8 are its numbers

theorem Byte.valuesOne ∀ (a: Nat) (small: a < 256): List.map (List.map [a] Byte.wrap) (.value) = [a] :=
  rewrite Nat.modSmall a 256 small

theorem Byte.valuesTwo ∀ (a b: Nat)
    (smallA: a < 256)
    (smallB: b < 256):
    List.map (List.map [a, b] Byte.wrap) (.value) = [a, b] :=
  rewrite Nat.modSmall a 256 smallA, Nat.modSmall b 256 smallB

theorem Byte.valuesThree ∀ (a b c: Nat)
    (smallA: a < 256)
    (smallB: b < 256)
    (smallC: c < 256):
    List.map (List.map [a, b, c] Byte.wrap) (.value) = [a, b, c] :=
  rewrite Nat.modSmall a 256 smallA, Nat.modSmall b 256 smallB, Nat.modSmall c 256 smallC

theorem Byte.valuesFour ∀ (a b c d: Nat)
    (smallA: a < 256)
    (smallB: b < 256)
    (smallC: c < 256)
    (smallD: d < 256):
    List.map (List.map [a, b, c, d] Byte.wrap) (.value) = [a, b, c, d] :=
  rewrite Nat.modSmall a 256 smallA, Nat.modSmall b 256 smallB, Nat.modSmall c 256 smallC, Nat.modSmall d 256 smallD

--| The values of a character's UTF-8 bytes are [`Char.utf8`]'s numbers:
--| each is under 256, so wrapping it changed nothing.
theorem Char.utf8BytesValues ∀ (char: Char): List.map (Char.utf8Bytes char) (.value) = Char.utf8 char :=
  let top := Char.toNatLe char
  match char, top with
    | MkChar n valid, top =>
      let low := Nat.modLess n 64 (arithmetic)
      let middle := Nat.modLess (n / 64) 64 (arithmetic)
      let high := Nat.modLess (n / 4096) 64 (arithmetic)
      match one: Nat.leq n 127 with
        | True => Byte.valuesOne n (arithmetic)
        | False =>
          match two: Nat.leq n 2047 with
            | True => Byte.valuesTwo (192 + n / 64) (128 + n % 64) (arithmetic) (arithmetic)
            | False =>
              match three: Nat.leq n 65535 with
                | True =>
                  Byte.valuesThree
                    (224 + n / 4096)
                    (128 + n / 64 % 64)
                    (128 + n % 64)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                | False =>
                  Byte.valuesFour
                    (240 + n / 262144)
                    (128 + n / 4096 % 64)
                    (128 + n / 64 % 64)
                    (128 + n % 64)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)
                    (arithmetic)

--| Decoding the values of the characters' UTF-8 gives the characters back.
theorem Bytes.decodeEncodeUtf8 ∀ (chars: List Char):
    Bytes.decodeUtf8 (List.map (Bytes.encodeUtf8 chars) (.value)) = Some chars :=
  match chars with
    | [] => byComputing
    | [char, ..chars] =>
      calc Bytes.decodeUtf8 (List.map (List.append (Char.utf8Bytes char) (Bytes.encodeUtf8 chars)) (.value))
        _ = Bytes.decodeUtf8
            (List.append (List.map (Char.utf8Bytes char) (.value)) (List.map (Bytes.encodeUtf8 chars) (.value))) :=
          rewrite List.mapAppend (Char.utf8Bytes char) (Bytes.encodeUtf8 chars) (.value)
        _ = Bytes.decodeUtf8 (List.append (Char.utf8 char) (List.map (Bytes.encodeUtf8 chars) (.value))) :=
          rewrite Char.utf8BytesValues char
        _ = Bytes.decoded char.toNat (Bytes.decodeUtf8 (List.map (Bytes.encodeUtf8 chars) (.value))) :=
          Bytes.decodeUtf8Char char (List.map (Bytes.encodeUtf8 chars) (.value))
        _ = Bytes.decoded char.toNat (Some chars) := rewrite Bytes.decodeEncodeUtf8 chars
        _ = Some [char, ..chars] := Bytes.decodedToNat char chars

--| A text's UTF-8 reads back as the text: [`Bytes.toText`] accepts
--| everything [`Text.utf8`] makes, and loses nothing.
theorem Bytes.utf8RoundTrip ∀ (text: Text): text.utf8.toText = Some text := calc text.utf8.toText
  _ = Option.map (Bytes.decodeUtf8 (List.map (Bytes.encodeUtf8 text.toList) (.value))) Text.fromList := byComputing
  _ = Option.map (Some text.toList) Text.fromList := rewrite Bytes.decodeEncodeUtf8 text.toList
  _ = Some text := rewrite Text.fromToList text
