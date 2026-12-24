-- Numbers in the text round trip: `Json.Reader.number` reads back what
-- `Json.Number.toText` writes, for a number whose digits and whose exponent
-- are each written in at most the reader's limit of digits
-- (`Json.Number.digitsWithin`).

--| Whether the number's text has no run of digits longer than `maxDigits`.
--| The text is the digits and, unless it is 0, an `e` and the exponent,
--| each in decimal, so there are two runs.
def Json.Number.digitsWithin (number: Json.Number) (maxDigits: Nat): Bool :=
  Nat.digitCount number.digits.natAbs <= maxDigits && Nat.digitCount number.exponent.natAbs <= maxDigits

--| Whether no number in the value, at any depth, has a run of digits
--| longer than `maxDigits` in its text ([`Json.Number.digitsWithin`]).
--| [`Json.parse`] refuses a longer run, so only such a value's text is read
--| back.
@[noReceiver]
def Json.digitsWithin (maxDigits: Nat): (json: Json) → Bool
  | JNumber number => number.digitsWithin maxDigits
  | JList items => Json.itemsDigitsWithin maxDigits items
  | JObject fields => Json.fieldsDigitsWithin maxDigits fields
  | _ => True

--| [`Json.digitsWithin`] of each of an array's items.
def Json.itemsDigitsWithin (maxDigits: Nat): (items: List Json) → Bool
  | [] => True
  | [item, ..rest] => Json.digitsWithin maxDigits item && Json.itemsDigitsWithin maxDigits rest

--| [`Json.digitsWithin`] of each of an object's values.
def Json.fieldsDigitsWithin (maxDigits: Nat): (fields: List (Text, Json)) → Bool
  | [] => True
  | [(_, value), ..rest] => Json.digitsWithin maxDigits value && Json.fieldsDigitsWithin maxDigits rest

--| A fact about a number's text and the number, from the same fact about
--| any digits written out and the number they make: the digits are those
--| of [`Nat.digits`], so they are `[0]` or start with no 0, and there are
--| [`Nat.digitCount`] of them.
theorem Nat.toTextAs ∀ (n: Nat) (motive: List Char → Nat → Prop)
    (fact: ∀ (ds: List Nat) (all: Nat.Digits ds) (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0) (count: ds.length
      = Nat.digitCount n) => motive (ds.map Nat.digitChar) (Nat.fromDigits ds)):
    motive (Nat.toText n).toList n :=
  let canonical: (Nat.digits n).toList = [0] ∨ 1 ≤ (Nat.digits n).toList.headOr 0 := match n with
    | 0 => Inl Nat.digitsZero
    | Succ m => Inr (Nat.digitsHead (Succ m) arithmetic)
  let first := fact (Nat.digits n).toList (Nat.digitsDigits n) canonical (Nat.digitCountLength n).flipped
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
theorem Json.Reader.fractionEnds ∀ (maxDigits whole: Nat) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.fraction maxDigits whole rest = Ok (whole, 0, rest) :=
  match rest with | [] | [',', .._] | [']', .._] | ['}', .._] => byComputing

--| Where a value closes, a number has no exponent: it is 0.
theorem Json.Reader.exponentEnds ∀ (maxDigits: Nat) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.exponent maxDigits rest = Ok (0, rest) :=
  match rest with | [] | [',', .._] | [']', .._] | ['}', .._] => byComputing

--| Where no digit follows, the run is empty: the value and count stay.
theorem Json.Reader.digitsNone ∀ (room value count: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.digits room value count rest = (value, count, rest) :=
  match rest with
    | [] => byComputing
    | [char, ..more] =>
      match e: char.isAsciiDigit with
        | False => byComputing

--| The reader takes digits written out, with room for them all and no
--| digit after them, as the number they make after `value`, and counts
--| them.
theorem Json.Reader.digitsRun ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (room value count: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: ds.length ≤ room):
    Json.Reader.digits room value count (ds.map Nat.digitChar ++ rest)
      = (List.foldLeft ds value (acc digit => acc * 10 + digit), ds.length + count, rest) :=
  match ds, all, room with
    | [], _, _ => Json.Reader.digitsNone room value count rest stops
    | [d, ..more], Both small others, Succ less =>
      let step: more.length + Succ count = Succ (more.length + count) := arithmetic
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite Json.Reader.digitsRun more others less (value * 10 + d) (Succ count) rest stops arithmetic, step
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A `0` with no digit after it is the whole part 0.
theorem Json.Reader.wholePartZero ∀ (maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest):
    Json.Reader.wholePart maxDigits ['0', ..rest] = Ok (0, rest) :=
  match rest with
    | [] => byComputing
    | [char, ..more] =>
      match e: char.isAsciiDigit with
        | False => byComputing

--| Digits written out that start with no 0, at most `maxDigits` of them,
--| are read as the whole part they make.
theorem Json.Reader.wholePartDigits ∀ (d: Nat) (more: List Nat)
    (all: Nat.Digits [d, ..more])
    (leads: 1 ≤ d)
    (maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: Succ more.length ≤ maxDigits):
    Json.Reader.wholePart maxDigits ([d, ..more].map Nat.digitChar ++ rest) = Ok (Nat.fromDigits [d, ..more], rest) :=
  let within: (maxDigits < Succ (more.length + 0)) = False := arithmetic
  match d with
    | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
      rewrite Json.Reader.digitsRun [d, ..more] all maxDigits 0 0 rest stops fits, within
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Digits written out that are `[0]` or start with no 0 are read as the
--| whole part they make.
theorem Json.Reader.wholePartCanonical ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0)
    (maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: ds.length ≤ maxDigits):
    Json.Reader.wholePart maxDigits (ds.map Nat.digitChar ++ rest) = Ok (Nat.fromDigits ds, rest) :=
  match canonical with
    | Inl zero => rewrite zero then Json.Reader.wholePartZero maxDigits rest stops
    | Inr leads =>
      match ds with
        | [d, ..more] => Json.Reader.wholePartDigits d more all leads maxDigits rest stops fits

--| A number's text, of at most `maxDigits` digits, is read as its whole
--| part.
theorem Json.Reader.wholePartNat ∀ (n maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (within: Nat.digitCount n ≤ maxDigits):
    Json.Reader.wholePart maxDigits ((Nat.toText n).toList ++ rest) = Ok (n, rest) :=
  Nat.toTextAs n
    (chars value => Json.Reader.wholePart maxDigits (chars ++ rest) = Ok (value, rest))
    (ds all canonical count =>
      Json.Reader.wholePartCanonical ds all canonical maxDigits rest stops (rewrite count then within))

--| One or more digits written out, at most `maxDigits` of them, are read
--| as the exponent's size.
theorem Json.Reader.exponentDigitsList ∀ (d: Nat) (more: List Nat)
    (all: Nat.Digits [d, ..more])
    (maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: Succ more.length ≤ maxDigits):
    Json.Reader.exponentDigits maxDigits ([d, ..more].map Nat.digitChar ++ rest)
      = Ok (Nat.fromDigits [d, ..more], rest) :=
  let within: (maxDigits < Succ (more.length + 0)) = False := arithmetic
  rewrite Json.Reader.digitsRun [d, ..more] all maxDigits 0 0 rest stops fits, within

--| A number's text, of at most `maxDigits` digits, is read as an
--| exponent's size.
theorem Json.Reader.exponentDigitsNat ∀ (n maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (within: Nat.digitCount n ≤ maxDigits):
    Json.Reader.exponentDigits maxDigits ((Nat.toText n).toList ++ rest) = Ok (n, rest) :=
  Nat.toTextAs n
    (chars value => Json.Reader.exponentDigits maxDigits (chars ++ rest) = Ok (value, rest))
    (ds all canonical count =>
      let some: 1 ≤ ds.length := rewrite count then Nat.digitsNonEmpty n
      let fits: ds.length ≤ maxDigits := rewrite count then within
      match ds with | [d, ..more] => Json.Reader.exponentDigitsList d more all maxDigits rest stops fits)

--| Digits written out with no sign are read as the exponent they make.
theorem Json.Reader.signedExponentList ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length)
    (maxDigits: Nat) (rest: List Char) (stops: Json.Reader.noDigit rest)
    (fits: ds.length ≤ maxDigits):
    Json.Reader.signedExponent maxDigits (ds.map Nat.digitChar ++ rest) = Ok ((Nat.fromDigits ds).toInt, rest) :=
  match ds, all with
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite Json.Reader.exponentDigitsList d more (Both small others) maxDigits rest stops fits
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| An integer's text is read as that exponent: the printer writes a minus
--| for a negative one and no plus.
theorem Json.Reader.signedExponentInt ∀ (exponent: Int) (maxDigits: Nat)
    (rest: List Char) (stops: Json.Reader.noDigit rest)
    (within: Nat.digitCount exponent.natAbs ≤ maxDigits):
    Json.Reader.signedExponent maxDigits (exponent.toText.toList ++ rest) = Ok (exponent, rest) :=
  match exponent with
    | OfNat n =>
      Nat.toTextAs n
        (chars value => Json.Reader.signedExponent maxDigits (chars ++ rest) = Ok (value.toInt, rest))
        (ds all canonical count =>
          Json.Reader.signedExponentList ds all
            (rewrite count then Nat.digitsNonEmpty n)
            maxDigits
            rest
            stops
            (rewrite count then within))
    | NegSucc n => rewrite Json.Reader.exponentDigitsNat (Succ n) maxDigits rest stops within

--| What the printer writes after a number's digits: nothing for an
--| exponent of 0, else `e` and the exponent ([`Json.Number.toTextChars`]).
def Json.Number.exponentChars (exponent: Int): List Char :=
  if exponent == 0 then [] else ['e', ..exponent.toText.toList]

--| A number's text is its digits' text, then its exponent's part.
theorem Json.Number.toTextChars ∀ (number: Json.Number):
    number.toText.toList = number.digits.toText.toList ++ Json.Number.exponentChars number.exponent :=
  match number with
    | { digits, exponent = OfNat 0 } => (List.appendNil digits.toText.toList).flipped
    | { digits, exponent = OfNat (Succ k) } | { digits, exponent = NegSucc k } => byComputing

--| No digit follows a number's digits: its exponent's part starts with
--| `e`, or is empty before what closes the value.
theorem Json.Reader.exponentCharsNoDigit ∀ (exponent: Int) (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.noDigit (Json.Number.exponentChars exponent ++ rest) = True :=
  match exponent with
    | OfNat 0 => Json.Reader.endsNoDigit rest ends
    | OfNat (Succ k) | NegSucc k => byComputing

--| No fraction follows a number's digits: the printer writes no point.
theorem Json.Reader.exponentCharsNoFraction ∀ (maxDigits whole: Nat) (exponent: Int)
    (rest: List Char) (ends: Json.Reader.ends rest):
    Json.Reader.fraction maxDigits whole (Json.Number.exponentChars exponent ++ rest)
      = Ok (whole, 0, Json.Number.exponentChars exponent ++ rest) :=
  match exponent with
    | OfNat 0 => Json.Reader.fractionEnds maxDigits whole rest ends
    | OfNat (Succ k) | NegSucc k => byComputing

--| The exponent's part of a number's text is read as the exponent, up to
--| what closes the value.
theorem Json.Reader.exponentCharsRead ∀ (maxDigits: Nat) (exponent: Int) (rest: List Char) (ends: Json.Reader.ends rest)
    (within: Nat.digitCount exponent.natAbs ≤ maxDigits):
    Json.Reader.exponent maxDigits (Json.Number.exponentChars exponent ++ rest) = Ok (exponent, rest) :=
  match exponent with
    | OfNat 0 => Json.Reader.exponentEnds maxDigits rest ends
    | OfNat (Succ k) =>
      Json.Reader.signedExponentInt (OfNat (Succ k)) maxDigits rest (Json.Reader.endsNoDigit rest ends) within
    | NegSucc k => Json.Reader.signedExponentInt (NegSucc k) maxDigits rest (Json.Reader.endsNoDigit rest ends) within

--| Digits written out, `[0]` or starting with no 0, then no fraction and
--| an exponent, are read as the number with those digits and that
--| exponent.
theorem Json.Reader.numberCanonical ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (canonical: ds = [0] ∨ 1 ≤ ds.headOr 0)
    (some: 1 ≤ ds.length)
    (maxDigits: Nat) (exponent: Int) (after rest: List Char)
    (fits: ds.length ≤ maxDigits) (stops: Json.Reader.noDigit after)
    (noFraction: ∀ (whole: Nat) => Json.Reader.fraction maxDigits whole after = Ok (whole, 0, after))
    (reads: Json.Reader.exponent maxDigits after = Ok (exponent, rest)):
    Json.Reader.number maxDigits (ds.map Nat.digitChar ++ after)
      = Ok (JNumber { digits = (Nat.fromDigits ds).toInt, exponent }, rest) :=
  match ds, all with
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
          rewrite Json.Reader.wholePartCanonical [d, ..more] (Both small others) canonical maxDigits after stops fits,
              noFraction (Nat.fromDigits [d, ..more]),
              reads,
              Int.addZero exponent
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A number's text with no sign, then no fraction and an exponent, is
--| read as the number.
theorem Json.Reader.numberNonNeg ∀ (n maxDigits: Nat) (exponent: Int) (after rest: List Char)
    (within: Nat.digitCount n ≤ maxDigits) (stops: Json.Reader.noDigit after)
    (noFraction: ∀ (whole: Nat) => Json.Reader.fraction maxDigits whole after = Ok (whole, 0, after))
    (reads: Json.Reader.exponent maxDigits after = Ok (exponent, rest)):
    Json.Reader.number maxDigits ((Nat.toText n).toList ++ after) = Ok (JNumber { digits = OfNat n, exponent }, rest) :=
  Nat.toTextAs n
    (chars value =>
      Json.Reader.number maxDigits (chars ++ after) = Ok (JNumber { digits = value.toInt, exponent }, rest))
    (ds all canonical count =>
      Json.Reader.numberCanonical ds all canonical
        (rewrite count then Nat.digitsNonEmpty n)
        maxDigits
        exponent
        after
        rest
        (rewrite count then within)
        stops
        noFraction
        reads)

--| A minus and a positive number's text, then no fraction and an
--| exponent, are read as the negative number.
theorem Json.Reader.numberNeg ∀ (n maxDigits: Nat) (exponent: Int) (after rest: List Char)
    (within: Nat.digitCount (Succ n) ≤ maxDigits) (stops: Json.Reader.noDigit after)
    (noFraction: ∀ (whole: Nat) => Json.Reader.fraction maxDigits whole after = Ok (whole, 0, after))
    (reads: Json.Reader.exponent maxDigits after = Ok (exponent, rest)):
    Json.Reader.number maxDigits ['-', ..(Nat.toText (Succ n)).toList ++ after]
      = Ok (JNumber { digits = NegSucc n, exponent }, rest) :=
  rewrite Json.Reader.wholePartNat (Succ n) maxDigits after stops within,
      noFraction (Succ n),
      reads,
      Int.addZero exponent

--| A number is read back from its text: the reader takes what
--| [`Json.Number.toText`] wrote, up to what closes the value, as the same
--| digits and exponent, if neither is longer than `maxDigits` digits.
--|
--| The text is the digits' text and the exponent's part
--| ([`Json.Number.toTextChars`]). The digits are read by
--| [`Json.Reader.numberNonNeg`] or [`Json.Reader.numberNeg`], which ask
--| of what follows that it starts with no digit, has no fraction and reads
--| as the exponent: the three `exponentChars` lemmas.
theorem Json.Reader.numberWritten ∀ (number: Json.Number) (maxDigits: Nat) (rest: List Char)
    (ends: Json.Reader.ends rest) (within: number.digitsWithin maxDigits):
    Json.Reader.number maxDigits (number.toText.toList ++ rest) = Ok (JNumber number, rest) :=
  match number with
    | { digits, exponent } =>
      rewrite Json.Number.toTextChars { digits, exponent },
          List.appendAssoc digits.toText.toList (Json.Number.exponentChars exponent) rest then
        match digits with
          | OfNat n =>
            Json.Reader.numberNonNeg n maxDigits exponent
              (Json.Number.exponentChars exponent ++ rest)
              rest
              within.left
              (Json.Reader.exponentCharsNoDigit exponent rest ends)
              (whole => Json.Reader.exponentCharsNoFraction maxDigits whole exponent rest ends)
              (Json.Reader.exponentCharsRead maxDigits exponent rest ends within.right)
          | NegSucc n =>
            Json.Reader.numberNeg n maxDigits exponent
              (Json.Number.exponentChars exponent ++ rest)
              rest
              within.left
              (Json.Reader.exponentCharsNoDigit exponent rest ends)
              (whole => Json.Reader.exponentCharsNoFraction maxDigits whole exponent rest ends)
              (Json.Reader.exponentCharsRead maxDigits exponent rest ends within.right)

--| A value that starts with a digit is read as a number.
theorem Json.Reader.valueDigit ∀ (d: Nat)
    (small: d ≤ 9)
    (maxDigits fuel depth: Nat) (tail: List Char):
    Json.Reader.value maxDigits (Succ fuel) depth [Nat.digitChar d, ..tail]
      = Json.Reader.number maxDigits [Nat.digitChar d, ..tail] :=
  match d with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
    | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A number's text is read as a number: it starts with a minus or a
--| digit, not with what starts another kind of value.
theorem Json.Reader.valueOfNumber ∀ (number: Json.Number) (maxDigits fuel depth: Nat) (tail: List Char):
    Json.Reader.value maxDigits (Succ fuel) depth (number.toText.toList ++ tail)
      = Json.Reader.number maxDigits (number.toText.toList ++ tail) :=
  match number with
    | { digits, exponent } =>
      rewrite Json.Number.toTextChars { digits, exponent },
          List.appendAssoc digits.toText.toList (Json.Number.exponentChars exponent) tail then
        match digits with
          | NegSucc n => byComputing
          | OfNat n =>
            Nat.toTextAs n
              (chars value =>
                Json.Reader.value maxDigits (Succ fuel) depth (chars ++ (Json.Number.exponentChars exponent ++ tail))
                  = Json.Reader.number maxDigits (chars ++ (Json.Number.exponentChars exponent ++ tail)))
              (ds all canonical count =>
                let some: 1 ≤ ds.length := rewrite count then Nat.digitsNonEmpty n
                match ds, all with
                  | [d, ..more], Both small others =>
                    Json.Reader.valueDigit d arithmetic maxDigits fuel depth
                      (more.map Nat.digitChar ++ (Json.Number.exponentChars exponent ++ tail)))

--| A number is read back from its text as a value
--| ([`Json.Reader.numberWritten`]).
theorem Json.Reader.valueNumber ∀ (number: Json.Number) (maxDigits fuel depth: Nat) (rest: List Char)
    (ends: Json.Reader.ends rest) (within: number.digitsWithin maxDigits):
    Json.Reader.value maxDigits (Succ fuel) depth (number.toText.toList ++ rest) = Ok (JNumber number, rest) :=
  Eq.trans
    (Json.Reader.valueOfNumber number maxDigits fuel depth rest)
    (Json.Reader.numberWritten number maxDigits rest ends within)

--| A whole number within ±(2^53 − 1), such as a `SafeNat`'s or a
--| `SafeInt`'s value, is within the reader's limit of digits: it has at
--| most 16, and no exponent.
theorem Json.digitsWithinInt ∀ (n: Int)
    (fits: n.natAbs ≤ 9007199254740991):
    Json.digitsWithin Json.maxDigits (Json.int n) = True :=
  let small: Nat.digitCount n.natAbs ≤ Json.maxDigits :=
    Nat.leTrans
      (Nat.digitCount n.natAbs)
      (Nat.digitCount 9007199254740991)
      Json.maxDigits
      (Nat.digitsLengthMono n.natAbs 9007199254740991 fits)
      byComputing
  rewrite small
