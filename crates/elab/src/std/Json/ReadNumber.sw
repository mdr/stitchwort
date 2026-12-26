-- Numbers in the text round trip: `Json.Reader.number` reads back what
-- `Json.Number.toText` writes, however many digits it has.

--| A fact about a number's text and the number, from the same fact about
--| any digits written out and the number they make: the digits are those
--| of [`Nat.digits`], so there is at least one, and they are `[0]` or
--| start with no 0.
theorem Nat.toTextAs ∀ (n: Nat) (motive: List Char → Nat → Prop)
    (fact: ∀ (ds: List Nat) (all: Nat.Digits ds) (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0) (some: 1 ≤ ds.length) => motive
      (ds.map Nat.digitChar)
      (Nat.fromDigits ds)):
    motive (Nat.toText n).toList n :=
  let canonical: (Nat.digits n).toList = [0] ∨ 1 ≤ (Nat.digits n).toList.headOr 0 := match n with
    | 0 => Inl Nat.digitsZero
    | Succ m => Inr (Nat.digitsHead (Succ m) arithmetic)
  let some: 1 ≤ (Nat.digits n).length := byComputing
  let first := fact (Nat.digits n).toList (Nat.digitsDigits n) canonical some
  let second := Eq.subst (v => motive ((Nat.digits n).toList.map Nat.digitChar) v) (Nat.fromDigitsDigits n) first
  Eq.subst (l => motive l n) (Char.toTextMap n).flipped second

--| Whether what follows is not a digit: where a run of digits ends.
def Json.Reader.noDigit: (rest: List Char) → Bool
  | [] => True
  | [char, .._] => !char.isAsciiDigit

--| Whether what follows a value closes it: the end of the text, a comma, or
--| a closing bracket or brace. What the printer writes after a number.
def Json.Reader.ends: (rest: List Char) → Bool := matches
  | []
  | [',', .._]
  | [']', .._]
  | ['}', .._]

--| What closes a value is not a digit.
theorem Json.Reader.endsNoDigit ∀ (rest: List Char) (ends: Json.Reader.ends rest): Json.Reader.noDigit rest = True :=
  match rest with | [] | [',', .._] | [']', .._] | ['}', .._] => byComputing

--| Where a value closes, a number has no fraction.
theorem Json.Reader.fractionEnds ∀ (whole: Nat) (wholeChars rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.fraction whole wholeChars rest = Ok (whole, 0, rest) :=
  match rest with | [] | [',', .._] | [']', .._] | ['}', .._] => byComputing

--| Where a value closes, a number has no exponent: it is 0.
theorem Json.Reader.exponentEnds ∀ (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.exponent rest = Ok (0, rest) :=
  match rest with | [] | [',', .._] | [']', .._] | ['}', .._] => byComputing

--| Where no digit follows, the run is empty: the value and count stay.
theorem Json.Reader.digitsNone ∀ (value count: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.digits value count rest = (value, count, rest) :=
  match rest with
    | [] => byComputing
    | [char, ..more] =>
      match e: char.isAsciiDigit with
        | False => byComputing

--| Digits written out, no more than a short run and with no digit after
--| them, are read as the number they make after `value`, and counted.
theorem Json.Reader.digitsShort ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (value count: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: ds.length + count ≤ Json.Reader.shortRun):
    Json.Reader.digits value count (ds.map Nat.digitChar ++ rest)
      = (List.foldLeft ds value (acc digit => acc * 10 + digit), ds.length + count, rest) :=
  match ds, all with
    | [], _ => Json.Reader.digitsNone value count rest stops
    | [d, ..more], Both small others =>
      let step: more.length + (count + 1) = Succ (more.length + count) := arithmetic
      let room: (count < Json.Reader.shortRun) = True := arithmetic
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite room, Json.Reader.digitsShort more others (value * 10 + d) (count + 1) rest stops arithmetic, step
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Digits written out that are more than a short run are counted one past
--| it, whatever follows them.
theorem Json.Reader.digitsLong ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (value count: Nat) (rest: List Char)
    (within: count ≤ Json.Reader.shortRun)
    (long: Json.Reader.shortRun < ds.length + count):
    ∃ (reached: Nat) (left: List Char) => Json.Reader.digits value count (ds.map Nat.digitChar ++ rest)
      = (reached, Json.Reader.shortRun + 1, left) :=
  match ds, all with
    | [], _ => Void.impossible arithmetic
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          match room: count < Json.Reader.shortRun with
            | True => Json.Reader.digitsLong more others (value * 10 + d) (count + 1) rest arithmetic arithmetic
            | False =>
              let full: count = Json.Reader.shortRun := arithmetic
              (value, [Nat.digitChar d, ..more.map Nat.digitChar ++ rest], rewrite full)
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Every character that writes a digit is a digit.
theorem Json.Reader.allDigits ∀ (ds: List Nat)
    (all: Nat.Digits ds):
    (ds.map Nat.digitChar).all (.isAsciiDigit) = True :=
  match ds, all with
    | [], _ => byComputing
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => Json.Reader.allDigits more others
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Digits written out with no digit after them are the run at the front.
theorem Json.Reader.digitRunWritten ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.digitRun (ds.map Nat.digitChar ++ rest) = (ds.map Nat.digitChar, rest) :=
  let none: List.takeWhile rest (.isAsciiDigit) = [] := match rest with
    | [] => byComputing
    | [char, ..more] =>
      match e: char.isAsciiDigit with
        | False => byComputing
  rewrite List.spanAppend (.isAsciiDigit) (ds.map Nat.digitChar) rest (Json.Reader.allDigits ds all) none

--| A run of digits written out spells the number they make.
theorem Json.Reader.runValueWritten ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length):
    Json.Reader.runValue (ds.map Nat.digitChar) = Nat.fromDigits ds :=
  rewrite Text.toNatMap ds some all

--| A `0` with no digit after it is the whole part 0.
theorem Json.Reader.wholePartZero ∀ (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.wholePart ['0', ..rest] = Ok (0, rest) :=
  match rest with
    | [] => byComputing
    | [char, ..more] =>
      match e: char.isAsciiDigit with
        | False => byComputing

--| Digits written out that start with no 0 are read as the whole part they
--| make, a short run digit by digit and a long one whole.
theorem Json.Reader.wholePartDigits ∀ (d: Nat) (more: List Nat)
    (all: Nat.Digits [d, ..more])
    (leads: 1 ≤ d)
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.wholePart ([d, ..more].map Nat.digitChar ++ rest) = Ok (Nat.fromDigits [d, ..more], rest) :=
  match d with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      match long: Json.Reader.shortRun < Succ (more.length + 0) with
        | False => rewrite Json.Reader.digitsShort [d, ..more] all 0 0 rest stops arithmetic, long
        | True =>
          let (reached, left, counted) := Json.Reader.digitsLong [d, ..more] all 0 0 rest byComputing arithmetic
          rewrite counted,
              Json.Reader.digitRunWritten [d, ..more] all rest stops,
              Json.Reader.runValueWritten [d, ..more] all byComputing
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Digits written out that are `[0]` or start with no 0 are read as the
--| whole part they make.
theorem Json.Reader.wholePartCanonical ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0)
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.wholePart (ds.map Nat.digitChar ++ rest) = Ok (Nat.fromDigits ds, rest) :=
  match canonical with
    | Inl zero => rewrite zero then Json.Reader.wholePartZero rest stops
    | Inr leads =>
      match ds with
        | [d, ..more] => Json.Reader.wholePartDigits d more all leads rest stops

--| A number's text is read as its whole part.
theorem Json.Reader.wholePartNat ∀ (n: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.wholePart ((Nat.toText n).toList ++ rest) = Ok (n, rest) :=
  Nat.toTextAs n (chars value => Json.Reader.wholePart (chars ++ rest) = Ok (value, rest)) (ds all canonical some =>
    Json.Reader.wholePartCanonical ds all canonical rest stops)

--| One or more digits written out are read as the exponent's size.
theorem Json.Reader.exponentDigitsList ∀ (d: Nat) (more: List Nat)
    (all: Nat.Digits [d, ..more])
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.exponentDigits ([d, ..more].map Nat.digitChar ++ rest) = Ok (Nat.fromDigits [d, ..more], rest) :=
  match long: Json.Reader.shortRun < Succ (more.length + 0) with
    | False => rewrite Json.Reader.digitsShort [d, ..more] all 0 0 rest stops arithmetic, long
    | True =>
      let (reached, left, counted) := Json.Reader.digitsLong [d, ..more] all 0 0 rest byComputing arithmetic
      rewrite counted,
          Json.Reader.digitRunWritten [d, ..more] all rest stops,
          Json.Reader.runValueWritten [d, ..more] all byComputing

--| Digits written out with no sign are read as the exponent they make.
theorem Json.Reader.signedExponentList ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length)
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.signedExponent (ds.map Nat.digitChar ++ rest) = Ok ((Nat.fromDigits ds).toInt, rest) :=
  match ds, all with
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite Json.Reader.exponentDigitsList d more (Both small others) rest stops
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| An integer's text is read as that exponent: the printer writes a minus
--| for a negative one and no plus.
theorem Json.Reader.signedExponentInt ∀ (exponent: Int) (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.signedExponent (exponent.toText.toList ++ rest) = Ok (exponent, rest) :=
  match exponent with
    | OfNat n =>
      Nat.toTextAs n
        (chars value => Json.Reader.signedExponent (chars ++ rest) = Ok (value.toInt, rest))
        (ds all canonical some => Json.Reader.signedExponentList ds all some rest stops)
    | NegSucc n =>
      let size: Json.Reader.exponentDigits ((Nat.toText (Succ n)).toList ++ rest) = Ok (Succ n, rest) :=
        Nat.toTextAs
          (Succ n)
          (chars value => Json.Reader.exponentDigits (chars ++ rest) = Ok (value, rest))
          (ds all canonical some =>
            match ds with
              | [d, ..more] => Json.Reader.exponentDigitsList d more all rest stops)
      rewrite size

--| What the printer writes after a number's digits: nothing for an
--| exponent of 0, else `e` and the exponent ([`Json.Number.toTextChars`]).
def Json.Number.exponentChars (exponent: Int): List Char :=
  if exponent == 0 then [] else ['e', ..exponent.toText.toList]

--| The text of a number written without a point is its digits' text, then
--| its exponent's part.
theorem Json.Number.toTextChars ∀ (number: Json.Number)
    (plain: number.hasPoint = False):
    number.toText.toList = number.digits.toText.toList ++ Json.Number.exponentChars number.exponent :=
  match number with
    | { digits, exponent = OfNat 0 } => (List.appendNil digits.toText.toList).flipped
    | { digits, exponent = OfNat (Succ k) } => byComputing
    | { digits, exponent = NegSucc k } => rewrite plain

--| The text of a number written with a point: a minus if it is negative,
--| then its size with the point in it.
theorem Json.Number.toTextPointed ∀ (number: Json.Number)
    (point: number.hasPoint = True):
    let size := Json.Number.pointedOnto [] number.digits.natAbs number.exponent.natAbs
    number.toText.toList = (if number.digits.isNeg then ['-', ..size] else size) :=
  rewrite point

--| What follows a size with a point in it may be written with it or after it.
theorem Json.Number.pointedAppend ∀ (places size: Nat) (before rest: List Char):
    Json.Number.pointedOnto before size places ++ rest = Json.Number.pointedOnto (before ++ rest) size places :=
  match places with
    | Succ places => Json.Number.pointedAppend places (size / 10) [Nat.digitChar (size % 10), ..before] rest
    | 0 => List.appendAssoc (Nat.toText size).toList ['.', ..before] rest

--| A size with a point in it starts with a digit, so a fact of every text
--| that does is a fact of it.
theorem Json.Number.pointedStarts ∀ (motive: List Char → Prop)
    (digit: ∀ (d: Nat) (small: d ≤ 9) (after: List Char) => motive [Nat.digitChar d, ..after])
    (places size: Nat) (rest: List Char):
    motive (Json.Number.pointedOnto rest size places) :=
  match places with
    | Succ places => Json.Number.pointedStarts motive digit places (size / 10) [Nat.digitChar (size % 10), ..rest]
    | 0 => Nat.toTextAs size (chars _ => motive (chars ++ ['.', ..rest])) (ds all canonical some =>
      match ds, all with
        | [d, ..more], Both small others => digit d arithmetic (more.map Nat.digitChar ++ ['.', ..rest]))

--| No digit follows a number's digits: its exponent's part starts with
--| `e`, or is empty before what closes the value.
theorem Json.Reader.exponentCharsNoDigit ∀ (exponent: Int) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.noDigit (Json.Number.exponentChars exponent ++ rest) = True :=
  match exponent with
    | OfNat 0 => Json.Reader.endsNoDigit rest ends
    | OfNat (Succ k) | NegSucc k => byComputing

--| No fraction follows a number's digits: the printer writes no point.
theorem Json.Reader.exponentCharsNoFraction ∀ (whole: Nat) (wholeChars: List Char) (exponent: Int)
    (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.fraction whole wholeChars (Json.Number.exponentChars exponent ++ rest)
      = Ok (whole, 0, Json.Number.exponentChars exponent ++ rest) :=
  match exponent with
    | OfNat 0 => Json.Reader.fractionEnds whole wholeChars rest ends
    | OfNat (Succ k) | NegSucc k => byComputing

--| The exponent's part of a number's text is read as the exponent, up to
--| what closes the value.
theorem Json.Reader.exponentCharsRead ∀ (exponent: Int) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.exponent (Json.Number.exponentChars exponent ++ rest) = Ok (exponent, rest) :=
  match exponent with
    | OfNat 0 => Json.Reader.exponentEnds rest ends
    | OfNat (Succ k) => Json.Reader.signedExponentInt (OfNat (Succ k)) rest (Json.Reader.endsNoDigit rest ends)
    | NegSucc k => Json.Reader.signedExponentInt (NegSucc k) rest (Json.Reader.endsNoDigit rest ends)

--| Digits written out, `[0]` or starting with no 0, then no fraction and
--| an exponent, are read as the number with those digits and that
--| exponent.
theorem Json.Reader.numberCanonical ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0)
    (some: 1 ≤ ds.length)
    (exponent: Int) (after rest: List Char) (stops: Json.Reader.noDigit after)
    (noFraction: ∀ (whole: Nat) (chars: List Char) => Json.Reader.fraction whole chars after = Ok (whole, 0, after))
    (reads: Json.Reader.exponent after = Ok (exponent, rest)):
    Json.Reader.number (ds.map Nat.digitChar ++ after)
      = Ok (JNumber { digits = (Nat.fromDigits ds).toInt, exponent }, rest) :=
  match ds, all with
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite Json.Reader.wholePartCanonical [d, ..more] (Both small others) canonical after stops,
              noFraction (Nat.fromDigits [d, ..more]) ([d, ..more].map Nat.digitChar ++ after),
              reads,
              Int.addZero exponent
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Decimals, at least one and no more than a short run, are read onto the
--| whole part and counted.
theorem Json.Reader.fractionDigits ∀ (whole: Nat) (chars: List Char) (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length)
    (short: ds.length ≤ 18)
    (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.fraction whole chars ['.', ..ds.map Nat.digitChar ++ rest]
      = Ok (List.foldLeft ds whole (acc digit => acc * 10 + digit), ds.length, rest) :=
  match ds with
    | [d, ..more] =>
      let long: (18 < Succ (more.length + 0)) = False := arithmetic
      rewrite Json.Reader.digitsShort [d, ..more] all whole 0 rest stops arithmetic, long, Nat.addZero more.length

--| One digit more in front of the decimals is one digit less of the size.
theorem Json.Number.lastDigit ∀ (size: Nat) (ds: List Nat):
    List.foldLeft [size % 10, ..ds] (size / 10) (acc digit => acc * 10 + digit)
      = List.foldLeft ds size (acc digit => acc * 10 + digit) :=
  let whole: size / 10 * 10 + size % 10 = size := arithmetic
  Eq.cong (from => List.foldLeft ds from (acc digit => acc * 10 + digit)) whole

--| The digits with the point in them are read as the size and the count of
--| decimals, after a minus or without one. `ds` are the decimals written
--| so far.
--|
--| By induction on the digits still to be split off `size`: each one goes
--| from its end to the front of `ds`, which changes neither the number
--| they make together nor the count of decimals.
theorem Json.Reader.numberPointed ∀ (negative: Bool) (places size: Nat) (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length + places)
    (short: ds.length + places ≤ 18)
    (rest: List Char) (ends: Json.Reader.ends rest):
    let chars := Json.Number.pointedOnto (ds.map Nat.digitChar ++ rest) size places
    let value := (List.foldLeft ds size (acc digit => acc * 10 + digit)).toInt
    Json.Reader.number (if negative then ['-', ..chars] else chars)
      = Ok (
        JNumber { digits = if negative then value.neg else value, exponent = 0 - (ds.length + places).toInt },
        rest
      ) :=
  match places with
    | Succ places =>
      let small: size % 10 ≤ 9 := arithmetic
      let count: Succ ds.length + places = ds.length + Succ places := arithmetic
      rewrite <- Json.Number.lastDigit size ds, <- count then
        Json.Reader.numberPointed negative places
          (size / 10)
          [size % 10, ..ds]
          (Both small all)
          arithmetic
          arithmetic
          rest
          ends
    | 0 =>
      let after := ['.', ..ds.map Nat.digitChar ++ rest]
      let read := (whole: Nat) (chars: List Char) =>
        Json.Reader.fractionDigits whole chars ds all arithmetic arithmetic rest (Json.Reader.endsNoDigit rest ends)
      match negative with
        | True =>
          rewrite Json.Reader.wholePartNat size after byComputing,
              read size ((Nat.toText size).toList ++ after),
              Json.Reader.exponentEnds rest ends
        | False =>
          Nat.toTextAs size
            (chars whole =>
              Json.Reader.number (chars ++ after)
                = Ok (
                  JNumber {
                    digits = (List.foldLeft ds whole (acc digit => acc * 10 + digit)).toInt,
                    exponent = 0 - (ds.length + 0).toInt
                  },
                  rest
                ))
            (ws all canonical some =>
              match ws, all with
                | [d, ..more], Both small others =>
                  match d with
                    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
                      rewrite Json.Reader.wholePartCanonical
                            [d, ..more]
                            (Both small others)
                            canonical
                            after
                            byComputing,
                          read (Nat.fromDigits [d, ..more]) ([d, ..more].map Nat.digitChar ++ after),
                          Json.Reader.exponentEnds rest ends
                    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases)

--| A number's digits and the exponent's part after them are read as the
--| number: what is written of one without a point.
theorem Json.Reader.numberPlain ∀ (number: Json.Number) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.number ((number.digits.toText.toList ++ Json.Number.exponentChars number.exponent) ++ rest)
      = Ok (JNumber number, rest) :=
  match number with
    | { digits, exponent } =>
      let after := Json.Number.exponentChars exponent ++ rest
      let stops := Json.Reader.exponentCharsNoDigit exponent rest ends
      let reads := Json.Reader.exponentCharsRead exponent rest ends
      rewrite List.appendAssoc digits.toText.toList (Json.Number.exponentChars exponent) rest then
        match digits with
          | OfNat n =>
            Nat.toTextAs n
              (chars value =>
                Json.Reader.number (chars ++ after) = Ok (JNumber { digits = value.toInt, exponent }, rest))
              (ds all canonical some =>
                Json.Reader.numberCanonical ds all canonical some exponent after rest stops
                  (whole chars => Json.Reader.exponentCharsNoFraction whole chars exponent rest ends)
                  reads)
          | NegSucc n =>
            rewrite Json.Reader.wholePartNat (Succ n) after stops,
                Json.Reader.exponentCharsNoFraction (Succ n) ((Nat.toText (Succ n)).toList ++ after) exponent rest ends,
                reads,
                Int.addZero exponent

--| A number's size with a point in it, after its minus if it has one, is
--| read as the number: what is written of one with a point.
theorem Json.Reader.numberSigned ∀ (number: Json.Number)
    (point: number.hasPoint = True)
    (rest: List Char) (ends: Json.Reader.ends rest):
    let size := Json.Number.pointedOnto [] number.digits.natAbs number.exponent.natAbs
    Json.Reader.number ((if number.digits.isNeg then ['-', ..size] else size) ++ rest) = Ok (JNumber number, rest) :=
  match number with
    | { digits, exponent = NegSucc before } =>
      let few: 0 + (before + 1) ≤ 18 := arithmetic
      match digits with
        | OfNat n =>
          rewrite Json.Number.pointedAppend (before + 1) n [] rest then
            Json.Reader.numberPointed False (before + 1) n [] byComputing arithmetic few rest ends
        | NegSucc n =>
          rewrite Json.Number.pointedAppend (before + 1) (Succ n) [] rest then
            Json.Reader.numberPointed True (before + 1) (Succ n) [] byComputing arithmetic few rest ends

--| A number is read back from its text: the reader takes what
--| [`Json.Number.toText`] wrote, up to what closes the value, as the same
--| digits and exponent, however many digits either has.
--|
--| A number written with a point is [`Json.Reader.numberSigned`]'s, and one
--| without [`Json.Reader.numberPlain`]'s: its text is the digits' text and
--| the exponent's part ([`Json.Number.toTextChars`]). The digits are read by
--| [`Json.Reader.numberCanonical`], or for a negative number, after the
--| minus, by [`Json.Reader.wholePartNat`]. Both ask of what follows that it
--| starts with no digit, has no fraction and reads as the exponent: the
--| three `exponentChars` lemmas.
theorem Json.Reader.numberWritten ∀ (number: Json.Number) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.number (number.toText.toList ++ rest) = Ok (JNumber number, rest) :=
  let read := (chars: List Char) => Json.Reader.number (chars ++ rest) = Ok (JNumber number, rest)
  match Bool.trueOrFalse number.hasPoint with
    | Inl point =>
      Eq.subst read (Json.Number.toTextPointed number point).flipped (Json.Reader.numberSigned number point rest ends)
    | Inr plain =>
      Eq.subst read (Json.Number.toTextChars number plain).flipped (Json.Reader.numberPlain number rest ends)

--| A value that starts with a digit is read as a number.
theorem Json.Reader.valueDigit ∀ (d: Nat)
    (small: d ≤ 9)
    (fuel depth: Nat) (tail: List Char):
    Json.Reader.value (Succ fuel) depth [Nat.digitChar d, ..tail] = Json.Reader.number [Nat.digitChar d, ..tail] :=
  match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A number's text starts with a minus or a digit, so a fact of every text
--| that does is a fact of it, whatever follows.
theorem Json.Number.toTextStarts ∀ (number: Json.Number) (motive: List Char → Prop)
    (minus: ∀ (after: List Char) => motive ['-', ..after])
    (digit: ∀ (d: Nat) (small: d ≤ 9) (after: List Char) => motive [Nat.digitChar d, ..after]) (tail: List Char):
    motive (number.toText.toList ++ tail) :=
  let holds := (chars: List Char) => motive (chars ++ tail)
  match Bool.trueOrFalse number.hasPoint with
    | Inl point =>
      Eq.subst holds
        (Json.Number.toTextPointed number point).flipped
        (match number.digits.isNeg with
          | True => minus _
          | False =>
            Json.Number.pointedStarts holds
              (d small after => digit d small (after ++ tail))
              number.exponent.natAbs
              number.digits.natAbs
              [])
    | Inr plain =>
      Eq.subst holds
        (Json.Number.toTextChars number plain).flipped
        (match number.digits with
          | NegSucc n => minus _
          | OfNat n =>
            Nat.toTextAs n
              (chars _ => motive ((chars ++ Json.Number.exponentChars number.exponent) ++ tail))
              (ds all canonical some =>
                match ds, all with
                  | [d, ..more], Both small others =>
                    digit d arithmetic ((more.map Nat.digitChar ++ Json.Number.exponentChars number.exponent) ++ tail)))

--| A number's text is read as a number: it starts with a minus or a
--| digit, not with what starts another kind of value.
theorem Json.Reader.valueOfNumber ∀ (number: Json.Number) (fuel depth: Nat) (tail: List Char):
    Json.Reader.value (Succ fuel) depth (number.toText.toList ++ tail)
      = Json.Reader.number (number.toText.toList ++ tail) :=
  Json.Number.toTextStarts number
    (chars => Json.Reader.value (Succ fuel) depth chars = Json.Reader.number chars)
    (after => byComputing)
    (d small after => Json.Reader.valueDigit d small fuel depth after)
    tail

--| A number is read back from its text as a value
--| ([`Json.Reader.numberWritten`]).
theorem Json.Reader.valueNumber ∀ (number: Json.Number) (fuel depth: Nat)
    (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.value (Succ fuel) depth (number.toText.toList ++ rest) = Ok (JNumber number, rest) :=
  Eq.trans (Json.Reader.valueOfNumber number fuel depth rest) (Json.Reader.numberWritten number rest ends)
