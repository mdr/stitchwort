--| The laws of [`Bytes.toTextLossy`]: a text's UTF-8 reads back as that
--| text ([`Bytes.utf8LossyRoundTrip`]), and bytes that read as text read
--| the same lossily ([`Bytes.toTextLossyOfToText`]), with the lemmas they
--| are built from.
-- A file of its own, so that programs using `Bytes` don't check these
-- proofs.

--| An ASCII byte is a character of one byte.
theorem Bytes.firstUtf8One ∀ (lead: Nat) (rest: List Nat)
    (ascii: lead < 128):
    Bytes.firstUtf8 [lead, ..rest] = (Some lead, 1) :=
  rewrite ascii

--| A lead of 194 to 223 and a continuation byte are a character of two
--| bytes.
theorem Bytes.firstUtf8Two ∀ (lead second: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (from: 194 ≤ lead)
    (to: lead ≤ 223)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191):
    Bytes.firstUtf8 [lead, second, ..rest] = (Some ((lead - 192) * 64 + (second - 128)), 2) :=
  rewrite notOne, from, to, secondFrom, secondTo

--| A lead of 224 to 239, a second byte it allows and a continuation byte
--| are a character of three bytes.
theorem Bytes.firstUtf8Three ∀ (lead second third: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (notTwo: Nat.leq lead 223 = False)
    (to: lead ≤ 239)
    (allowed: Bytes.secondOfThree lead second = True)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191):
    Bytes.firstUtf8 [lead, second, third, ..rest]
      = (Some ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128)), 3) :=
  let twoFrom: 194 ≤ lead := arithmetic
  let from: 224 ≤ lead := arithmetic
  rewrite notOne, twoFrom, notTwo, from, to, allowed, thirdFrom, thirdTo

--| A lead of 240 to 244, a second byte it allows and two continuation
--| bytes are a character of four bytes.
theorem Bytes.firstUtf8Four ∀ (lead second third fourth: Nat) (rest: List Nat)
    (notOne: Nat.leq (Succ lead) 128 = False)
    (notTwo: Nat.leq lead 223 = False)
    (notThree: Nat.leq lead 239 = False)
    (to: lead ≤ 244)
    (allowed: Bytes.secondOfFour lead second = True)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191)
    (fourthFrom: 128 ≤ fourth)
    (fourthTo: fourth ≤ 191):
    Bytes.firstUtf8 [lead, second, third, fourth, ..rest]
      = (Some ((lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128)), 4) :=
  let twoFrom: 194 ≤ lead := arithmetic
  let threeFrom: 224 ≤ lead := arithmetic
  let from: 240 ≤ lead := arithmetic
  rewrite notOne, twoFrom, notTwo, threeFrom, notThree, from, to, allowed, thirdFrom, thirdTo, fourthFrom, fourthTo

--| The second byte of a three-byte character below the surrogates is one
--| its lead allows: the two bytes, read as a number in base 64, are from
--| `224, 160` (U+0800) to `237, 159` (U+D7FF).
theorem Bytes.secondOfThreeBelow ∀ (lead second: Nat)
    (from: 128 ≤ second)
    (to: second ≤ 191)
    (shortest: 224 * 64 + 160 ≤ lead * 64 + second)
    (below: lead * 64 + second ≤ 237 * 64 + 159):
    Bytes.secondOfThree lead second = True :=
  match first: Nat.leq lead 224 with
    | True => rewrite (arithmetic: lead ≤ 236), (arithmetic: 160 ≤ second), to
    | False =>
      match middle: Nat.leq lead 236 with
        | True => rewrite from, to
        | False => rewrite (arithmetic: lead ≤ 237), from, (arithmetic: second ≤ 159)

--| The second byte of a three-byte character above the surrogates (a lead
--| of 238 or 239) is any continuation byte.
theorem Bytes.secondOfThreeAbove ∀ (lead second: Nat)
    (from: 128 ≤ second)
    (to: second ≤ 191)
    (above: 238 ≤ lead):
    Bytes.secondOfThree lead second = True :=
  rewrite (arithmetic: Nat.leq lead 224 = False),
      (arithmetic: Nat.leq lead 236 = False),
      (arithmetic: Nat.leq lead 237 = False),
      from,
      to

--| The second byte of a four-byte character is one its lead allows: the
--| two bytes, read as a number in base 64, are from `240, 144` (U+10000)
--| to `244, 143` (U+10FFFF).
theorem Bytes.secondOfFourIn ∀ (lead second: Nat)
    (from: 128 ≤ second)
    (to: second ≤ 191)
    (shortest: 240 * 64 + 144 ≤ lead * 64 + second)
    (top: lead * 64 + second ≤ 244 * 64 + 143):
    Bytes.secondOfFour lead second = True :=
  match first: Nat.leq lead 240 with
    | True => rewrite (arithmetic: lead ≤ 243), (arithmetic: 144 ≤ second), to
    | False =>
      match last: Nat.leq lead 243 with
        | True => rewrite from, to
        | False => rewrite from, (arithmetic: second ≤ 143)

-- What the lossy decoder does with a well-formed character

--| Lossy decoding steps over a well-formed character at the front.
theorem Bytes.decodeLossyStep ∀ (bytes: List Nat) (fuel: Nat) (char: Char) (more: Nat)
    (first: Bytes.firstUtf8 bytes = (Some char.toNat, Succ more)):
    Bytes.decodeLossy (Succ fuel) bytes = [char, ..Bytes.decodeLossy fuel (List.drop bytes (Succ more))] :=
  rewrite first, Char.fromNatToNat char

--| Lossy decoding of a character's UTF-8, with anything after it, gives the
--| character and goes on with what is after. One case for each length of
--| encoding, as in [`Bytes.decodeUtf8Char`]; a three-byte character is
--| below the surrogates or above them, which is what the second byte's
--| narrower ranges ask.
theorem Bytes.decodeLossyChar ∀ (char: Char) (rest: List Nat) (fuel: Nat):
    Bytes.decodeLossy (Succ fuel) (List.append (Char.utf8 char) rest) = [char, ..Bytes.decodeLossy fuel rest] :=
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
        | True => Bytes.decodeLossyStep [n, ..rest] fuel (MkChar n valid) 0 (Bytes.firstUtf8One n rest (arithmetic))
        | False =>
          match two: Nat.leq n 2047 with
            | True =>
              Bytes.decodeLossyStep
                [192 + n / 64, 128 + n % 64, ..rest]
                fuel
                (MkChar n valid)
                1
                (calc Bytes.firstUtf8 [192 + n / 64, 128 + n % 64, ..rest]
                  _ = (Some ((192 + n / 64 - 192) * 64 + (128 + n % 64 - 128)), 2) :=
                    Bytes.firstUtf8Two
                      (192 + n / 64)
                      (128 + n % 64)
                      rest
                      (arithmetic)
                      (arithmetic)
                      (arithmetic)
                      (arithmetic)
                      (arithmetic)
                  _ = (Some n, 2) := rewrite (arithmetic: (192 + n / 64 - 192) * 64 + (128 + n % 64 - 128) = n))
            | False =>
              match three: Nat.leq n 65535 with
                | True =>
                  let allowed: Bytes.secondOfThree (224 + n / 4096) (128 + n / 64 % 64) = True :=
                    match surrogates: Nat.leq 55296 n with
                      | False =>
                        Bytes.secondOfThreeBelow
                          (224 + n / 4096)
                          (128 + n / 64 % 64)
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                      | True =>
                        match inside: Nat.leq n 57343 with
                          | False =>
                            Bytes.secondOfThreeAbove
                              (224 + n / 4096)
                              (128 + n / 64 % 64)
                              (arithmetic)
                              (arithmetic)
                              (arithmetic)
                  Bytes.decodeLossyStep
                    [224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                    fuel
                    (MkChar n valid)
                    2
                    (calc Bytes.firstUtf8 [224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                      _ = (
                          Some ((224 + n / 4096 - 224) * 4096 + (128 + n / 64 % 64 - 128) * 64 + (128 + n % 64 - 128)),
                          3
                        ) :=
                        Bytes.firstUtf8Three
                          (224 + n / 4096)
                          (128 + n / 64 % 64)
                          (128 + n % 64)
                          rest
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                          allowed
                          (arithmetic)
                          (arithmetic)
                      _ = (Some n, 3) :=
                        rewrite (arithmetic: (224 + n / 4096 - 224) * 4096
                          + (128 + n / 64 % 64 - 128) * 64
                          + (128 + n % 64 - 128)
                          = n))
                | False =>
                  Bytes.decodeLossyStep
                    [240 + n / 262144, 128 + n / 4096 % 64, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                    fuel
                    (MkChar n valid)
                    3
                    (calc Bytes.firstUtf8
                      [240 + n / 262144, 128 + n / 4096 % 64, 128 + n / 64 % 64, 128 + n % 64, ..rest]
                      _ = (
                          Some
                            ((240 + n / 262144 - 240) * 262144
                              + (128 + n / 4096 % 64 - 128) * 4096
                              + (128 + n / 64 % 64 - 128) * 64
                              + (128 + n % 64 - 128)),
                          4
                        ) :=
                        Bytes.firstUtf8Four
                          (240 + n / 262144)
                          (128 + n / 4096 % 64)
                          (128 + n / 64 % 64)
                          (128 + n % 64)
                          rest
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                          (Bytes.secondOfFourIn
                            (240 + n / 262144)
                            (128 + n / 4096 % 64)
                            (arithmetic)
                            (arithmetic)
                            (arithmetic)
                            (arithmetic))
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                          (arithmetic)
                      _ = (Some n, 4) :=
                        rewrite (arithmetic: (240 + n / 262144 - 240) * 262144
                          + (128 + n / 4096 % 64 - 128) * 4096
                          + (128 + n / 64 % 64 - 128) * 64
                          + (128 + n % 64 - 128)
                          = n))

--| A character's UTF-8 has a byte at least.
theorem Char.utf8BytesLength ∀ (char: Char): 1 ≤ (Char.utf8Bytes char).length := match Nat.leq char.toNat 127 with
  | True => byComputing
  | False =>
    match Nat.leq char.toNat 2047 with
      | True => byComputing
      | False =>
        match Nat.leq char.toNat 65535 with
          | True | False => byComputing

--| Characters' UTF-8 has a byte for each character at least, so its length
--| is fuel enough to decode it.
theorem Bytes.encodeUtf8Length ∀ (chars: List Char): chars.length ≤ (Bytes.encodeUtf8 chars).length := match chars with
  | [] => byComputing
  | [char, ..chars] =>
    rewrite List.lengthAppend (Char.utf8Bytes char) (Bytes.encodeUtf8 chars) then
      arithmetic [Char.utf8BytesLength char, Bytes.encodeUtf8Length chars]

--| Lossy decoding of the values of the characters' UTF-8 gives the
--| characters back, with fuel for each of them.
theorem Bytes.decodeLossyEncodeUtf8 ∀ (chars: List Char) (fuel: Nat)
    (enough: chars.length ≤ fuel):
    Bytes.decodeLossy fuel (List.map (Bytes.encodeUtf8 chars) (.value)) = chars :=
  match chars, fuel, enough with
    | [], 0, _ => byComputing
    | [], Succ fuel, _ => byComputing
    | [char, ..chars], 0, enough => cases
    | [char, ..chars], Succ fuel, enough =>
      calc Bytes.decodeLossy
        (Succ fuel)
        (List.map (List.append (Char.utf8Bytes char) (Bytes.encodeUtf8 chars)) (.value))
        _ = Bytes.decodeLossy
            (Succ fuel)
            (List.append (List.map (Char.utf8Bytes char) (.value)) (List.map (Bytes.encodeUtf8 chars) (.value))) :=
          rewrite List.mapAppend (Char.utf8Bytes char) (Bytes.encodeUtf8 chars) (.value)
        _ = Bytes.decodeLossy (Succ fuel) (List.append (Char.utf8 char) (List.map (Bytes.encodeUtf8 chars) (.value))) :=
          rewrite Char.utf8BytesValues char
        _ = [char, ..Bytes.decodeLossy fuel (List.map (Bytes.encodeUtf8 chars) (.value))] :=
          Bytes.decodeLossyChar char (List.map (Bytes.encodeUtf8 chars) (.value)) fuel
        _ = [char, ..chars] := rewrite Bytes.decodeLossyEncodeUtf8 chars fuel (arithmetic)

--| A text's UTF-8 reads back as the text, lossily too: [`Bytes.toTextLossy`]
--| changes nothing in bytes that are UTF-8. (With [`Bytes.utf8RoundTrip`]:
--| on a text's UTF-8 it agrees with [`Bytes.toText`].)
theorem Bytes.utf8LossyRoundTrip ∀ (text: Text): text.utf8.toTextLossy = text := calc text.utf8.toTextLossy
  _ = Text.fromList
      (Bytes.decodeLossy (Bytes.encodeUtf8 text.toList).length (List.map (Bytes.encodeUtf8 text.toList) (.value))) :=
    byComputing
  _ = Text.fromList text.toList :=
    rewrite Bytes.decodeLossyEncodeUtf8 text.toList
      (Bytes.encodeUtf8 text.toList).length
      (Bytes.encodeUtf8Length text.toList)
  _ = text := Text.fromToList text

-- Bytes the strict decoder accepts

--| A number that is some character's code is a scalar value.
theorem Char.fromNatScalar ∀ (n: Nat) (char: Char) (found: Char.fromNat n = Some char): Char.isScalar n = True :=
  if scalar: Char.isScalar n = True then scalar
  else
    let none := rewrite Char.fromNat.eq.ifFalse n scalar at found then found
    Void.impossible (Option.noneNotSome char none)

--| The second byte of three that make a scalar value in its shortest form
--| is one the lead allows: the code is below the surrogates or above them.
theorem Bytes.secondOfThreeScalar ∀ (lead second third code: Nat)
    (sum: code = (lead - 224) * 4096 + (second - 128) * 64 + (third - 128))
    (leadFrom: 224 ≤ lead)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191)
    (shortest: 2048 ≤ code)
    (scalar: Char.isScalar code = True):
    Bytes.secondOfThree lead second = True :=
  match surrogates: Nat.leq 55296 code with
    | False => Bytes.secondOfThreeBelow lead second arithmetic arithmetic arithmetic arithmetic
    | True =>
      match inside: Nat.leq code 57343 with
        | False => Bytes.secondOfThreeAbove lead second arithmetic arithmetic arithmetic

--| The second byte of four that make a scalar value in its shortest form
--| is one the lead allows.
theorem Bytes.secondOfFourScalar ∀ (lead second third fourth code: Nat)
    (sum: code = (lead - 240) * 262144 + (second - 128) * 4096 + (third - 128) * 64 + (fourth - 128))
    (leadFrom: 240 ≤ lead)
    (secondFrom: 128 ≤ second)
    (secondTo: second ≤ 191)
    (thirdFrom: 128 ≤ third)
    (thirdTo: third ≤ 191)
    (fourthFrom: 128 ≤ fourth)
    (fourthTo: fourth ≤ 191)
    (shortest: 65536 ≤ code)
    (scalar: Char.isScalar code = True):
    Bytes.secondOfFour lead second = True :=
  match surrogates: Nat.leq 55296 code with
    | False => Bytes.secondOfFourIn lead second arithmetic arithmetic arithmetic arithmetic
    | True =>
      match inside: Nat.leq code 57343 with
        | False => Bytes.secondOfFourIn lead second arithmetic arithmetic arithmetic arithmetic

--| One step of the strict decoder is one step of the lossy one: where the
--| front of `bytes` is a well-formed character with this code (once the
--| code is known to be a scalar value), and the strict decoder gave `chars`
--| from the code and the rest, the lossy decoder gives `chars` too, if it
--| does for the rest (`next`). The fuel is for the bytes: one for this
--| character and one for each byte after it.
theorem Bytes.decodeLossyDecoded ∀ (bytes after: List Nat) (code more: Nat) (chars: List Char) (fuel: Nat)
    (first: Char.isScalar code = True → Bytes.firstUtf8 bytes = (Some code, Succ more))
    (dropped: List.drop bytes (Succ more) = after)
    (strict: Bytes.decoded code (Bytes.decodeUtf8 after) = Some chars)
    (next: ∀ (tail: List Char) (fuel: Nat) => after.length ≤ fuel
      → Bytes.decodeUtf8 after = Some tail
      → Bytes.decodeLossy fuel after = tail)
    (enough: Succ after.length ≤ fuel):
    Bytes.decodeLossy fuel bytes = chars :=
  match scalar: Char.fromNat code with
    | Some char =>
      match decodedAfter: Bytes.decodeUtf8 after with
        | Some tail =>
          let same := Option.someInjective strict
          match fuel, enough with
            | Succ less, fits =>
              rewrite <- same, first (Char.fromNatScalar code char scalar), scalar, dropped then
                Eq.cong (Cons char) (next tail less fits byComputing)

--| Where the strict decoder gives characters, the lossy one gives the same,
--| with fuel for each byte. By the strict decoder's own cases: each character
--| it accepts is one [`Bytes.firstUtf8`] finds ([`Bytes.decodeLossyDecoded`]),
--| the second byte's narrower ranges following from the code being a
--| scalar value in its shortest form.
theorem Bytes.decodeLossyOfUtf8 ∀ (bytes: List Nat) (chars: List Char) (fuel: Nat)
    (enough: bytes.length ≤ fuel)
    (strict: Bytes.decodeUtf8 bytes = Some chars):
    Bytes.decodeLossy fuel bytes = chars :=
  match bytes, strict with
    | [], strict =>
      rewrite <- Option.someInjective strict then
        (match fuel with
          | 0 => byComputing
          | Succ _ => byComputing)
    | [lead, ..rest], strict =>
      match one: Nat.leq (Succ lead) 128 with
        | True =>
          Bytes.decodeLossyDecoded
            [lead, ..rest]
            rest
            lead
            0
            chars
            fuel
            (_ => Bytes.firstUtf8One lead rest one)
            byComputing
            strict
            (tail fuel enough strict => Bytes.decodeLossyOfUtf8 rest tail fuel enough strict)
            arithmetic
        | False =>
          match rest, strict with
            | [second, ..rest2], strict =>
              match continues: Bytes.isContinuation second with
                | True =>
                  match two: Nat.leq 194 lead && Nat.leq lead 223 with
                    | True =>
                      Bytes.decodeLossyDecoded
                        [lead, second, ..rest2]
                        rest2
                        ((lead - 192) * 64 + (second - 128))
                        1
                        chars
                        fuel
                        (_ => Bytes.firstUtf8Two lead second rest2 one arithmetic arithmetic arithmetic arithmetic)
                        byComputing
                        strict
                        (tail fuel enough strict => Bytes.decodeLossyOfUtf8 rest2 tail fuel enough strict)
                        arithmetic
                    | False =>
                      match rest2, strict with
                        | [third, ..rest3], strict =>
                          match continues3: Bytes.isContinuation third with
                            | True =>
                              match three: Nat.leq 224 lead && Nat.leq lead 239 with
                                | True =>
                                  match shortest: Nat.leq 2048
                                    ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128)) with
                                    | True =>
                                      Bytes.decodeLossyDecoded
                                        [lead, second, third, ..rest3]
                                        rest3
                                        ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128))
                                        2
                                        chars
                                        fuel
                                        (scalar =>
                                          Bytes.firstUtf8Three lead second third rest3 one arithmetic arithmetic
                                            (Bytes.secondOfThreeScalar lead second third
                                              ((lead - 224) * 4096 + (second - 128) * 64 + (third - 128))
                                              byComputing
                                              arithmetic
                                              arithmetic
                                              arithmetic
                                              arithmetic
                                              arithmetic
                                              shortest
                                              scalar)
                                            arithmetic
                                            arithmetic)
                                        byComputing
                                        strict
                                        (tail fuel enough strict =>
                                          Bytes.decodeLossyOfUtf8 rest3 tail fuel enough strict)
                                        arithmetic
                                | False =>
                                  match rest3, strict with
                                    | [fourth, ..rest4], strict =>
                                      match continues4: Bytes.isContinuation fourth with
                                        | True =>
                                          match four: Nat.leq 240 lead && Nat.leq lead 244 with
                                            | True =>
                                              match shortest: Nat.leq 65536
                                                ((lead - 240) * 262144
                                                  + (second - 128) * 4096
                                                  + (third - 128) * 64
                                                  + (fourth - 128)) with
                                                | True =>
                                                  Bytes.decodeLossyDecoded
                                                    [lead, second, third, fourth, ..rest4]
                                                    rest4
                                                    ((lead - 240) * 262144
                                                      + (second - 128) * 4096
                                                      + (third - 128) * 64
                                                      + (fourth - 128))
                                                    3
                                                    chars
                                                    fuel
                                                    (scalar =>
                                                      Bytes.firstUtf8Four lead second third fourth rest4 one arithmetic
                                                          arithmetic arithmetic
                                                          (Bytes.secondOfFourScalar lead second third fourth
                                                            ((lead - 240) * 262144
                                                              + (second - 128) * 4096
                                                              + (third - 128) * 64
                                                              + (fourth - 128))
                                                            byComputing
                                                            arithmetic
                                                            arithmetic
                                                            arithmetic
                                                            arithmetic
                                                            arithmetic
                                                            arithmetic
                                                            arithmetic
                                                            shortest
                                                            scalar)
                                                          arithmetic
                                                          arithmetic
                                                          arithmetic
                                                          arithmetic)
                                                    byComputing
                                                    strict
                                                    (tail fuel enough strict =>
                                                      Bytes.decodeLossyOfUtf8 rest4 tail fuel enough strict)
                                                    arithmetic

--| Bytes that read as text read as the same text lossily:
--| [`Bytes.toTextLossy`] differs from [`Bytes.toText`] only where that
--| gives `None`.
theorem Bytes.toTextLossyOfToText ∀ (bytes: Bytes) (text: Text)
    (reads: bytes.toText = Some text):
    bytes.toTextLossy = text :=
  match strict: Bytes.decodeUtf8 bytes.toNats with
    | Some chars =>
      let enough: bytes.toNats.length ≤ bytes.length := arithmetic [List.lengthMap bytes.toList (.value)]
      rewrite Bytes.decodeLossyOfUtf8 bytes.toNats chars bytes.length enough strict then Option.someInjective reads

--| Numbers under 128 are the UTF-8 of the characters with those codes.
theorem Bytes.encodeUtf8Ascii ∀ (codes: List Nat)
    (ascii: List.All (code => code < 128) codes):
    ∃ (chars: List Char) => Bytes.encodeUtf8 chars = codes.map Byte.wrap :=
  match codes, ascii with
    | [], _ => Witness [] byComputing
    | [code, ..codes], (small, ascii) =>
      let (chars, same) := Bytes.encodeUtf8Ascii codes ascii
      let scalar: Char.isScalar code = True := (cases then arithmetic)
      let one: Nat.leq code 127 = True := arithmetic
      Witness [MkChar code scalar, ..chars] (rewrite one, same)

--| Bytes that are all ASCII are the UTF-8 of the text they read as.
theorem Bytes.utf8ToTextLossyAscii ∀ (codes: List Nat)
    (ascii: List.All (code => code < 128) codes):
    (Bytes.fromNats codes).toTextLossy.utf8 = Bytes.fromNats codes :=
  let (chars, same) := Bytes.encodeUtf8Ascii codes ascii
  let text: (Text.fromList chars).utf8 = Bytes.fromNats codes := Eq.cong Bytes.fromList same
  rewrite <- text, Bytes.utf8LossyRoundTrip (Text.fromList chars)
