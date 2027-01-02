--| A number's decimal text: how long it is, reading an `Int` back from its
--| text, and the text split at a place into a quotient's digits and the low
--| digits (`Nat.lowDigits`).
-- Apart from Digits.sw because these proofs use list and text lemmas that
-- every program using `Nat.digitCount` would otherwise load
-- (crates/driver/tests/library/import_cost.rs).

--| A number's text has as many characters as the number has digits.
theorem Nat.toTextLength ∀ (n: Nat): (Nat.toText n).length = Nat.digitCount n := calc (Nat.toText n).length
  _ = (List.map (Nat.digits n).toList Nat.digitChar).length := Eq.cong List.length (Char.toTextMap n)
  _ = (Nat.digits n).length := List.lengthMap (Nat.digits n).toList Nat.digitChar
  _ = Nat.digitCount n := (Nat.digitCountLength n).flipped

--| `digitChar` gives an ASCII digit for every number (`'9'` past nine).
theorem Nat.digitCharIsDigit ∀ (digit: Nat): digit.digitChar.isAsciiDigit := match digit with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => byComputing
  | _ => byComputing

--| Every character of a number's decimal text is a digit, `0` to `9`.
theorem Nat.toTextAllDigits ∀ (n: Nat): n.toText.toList.all Char.isAsciiDigit :=
  rewrite Char.toTextMap n then
    char among =>
      match List.memMapElim _ _ _ among with | (digit, _, same) => rewrite <- same then Nat.digitCharIsDigit digit

--| A number's decimal text has at least one character: `0` is written "0".
theorem Nat.toTextNotEmpty ∀ (n: Nat): n.toText.toList ≠ [] := rewrite Char.toTextMap n then empty => byFacts

--| A number's decimal text holds no blank, so it is one word of a line
--| ([`Text.wordsJoin`]).
theorem Nat.toTextNoWhitespace ∀ (n: Nat): ∀ (c ∈ n.toText.toList) => ¬c.isWhitespace := c member =>
  Char.notWhitespaceOfDigit c (List.allMember _ _ (Nat.toTextAllDigits n) c member)

--| A number's decimal text holds nothing but digits: no separator of a line is
--| in it, as [`Text.splitJoin`] asks. `Nat.notMemToText n '|' byDecision`.
theorem Nat.notMemToText ∀ (n: Nat) (c: Char) (other: ¬c.isAsciiDigit): c ∉ n.toText.toList := member =>
  other (List.allMember _ _ (Nat.toTextAllDigits n) c member)

--| A digit's character is not the minus sign.
theorem Nat.digitCharNotMinus ∀ (d: Nat) (h: d ≤ 9): Nat.equal (Nat.digitChar d).toNat 45 = False := match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
  | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| A character with a digit's value is that digit's character: no other
--| character reads as a digit. The converse of [`Char.digitValueChar`].
theorem Char.digitCharOfValue ∀ (char: Char) (digit: Nat)
    (is: char.digitValue = Some digit):
    digit ≤ 9 ∧ Nat.digitChar digit = char :=
  match low: Nat.leq 48 char.toNat, high: Nat.leq char.toNat 57 with
    | True, True =>
      let value: char.toNat = digit + 48 := arithmetic [Option.someInjective is]
      let same: (Nat.digitChar digit).toNat = digit + 48 := match digit with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
        | _ => arithmetic
      (arithmetic, Char.ext _ _ (Eq.trans same value.flipped))

--| A text that starts with a digit and reads as a `Nat` reads as that `Int`.
theorem Text.toIntOfDigit ∀ (text: Text) (n d: Nat) (rest: List Char)
    (digit: d ≤ 9)
    (starts: text.toList = [Nat.digitChar d, ..rest])
    (reads: text.toNat = Some n):
    text.toInt = Some (OfNat n) :=
  match text with
    | MkText chars =>
      let readsDigits: (MkText [Nat.digitChar d, ..rest]).toNat = Some n := rewrite <- starts then reads
      rewrite starts, Nat.digitCharNotMinus d digit, readsDigits

--| A text that spells one or more digits and reads as a `Nat` reads as that `Int`.
theorem Text.toIntOfDigits ∀ (text: Text) (n: Nat) (digits: List Nat)
    (nonEmpty: 1 ≤ digits.length)
    (all: Nat.Digits digits)
    (spelt: text.toList = digits.map Nat.digitChar)
    (reads: text.toNat = Some n):
    text.toInt = Some (OfNat n) :=
  match digits, all with
    | [d, ..more], Both small _ => Text.toIntOfDigit text n d (more.map Nat.digitChar) arithmetic spelt reads

--| Writing an integer in decimal and reading it back gives the integer.
theorem Text.toIntToText ∀ (x: Int): Text.toInt (Int.toText x) = Some x := match x with
  | NegSucc n => rewrite Text.fromToList (Nat.toText (Succ n)), Text.toNatToText (Succ n)
  | OfNat n =>
    Text.toIntOfDigits
      (Nat.toText n)
      n
      (Nat.digits n).toList
      (rewrite <- Nat.digitCountLength n then Nat.digitsNonEmpty n)
      (Nat.digitsDigits n)
      (Char.toTextMap n)
      (Text.toNatToText n)

--| Different integers are written differently: equal texts come from equal
--| integers.
theorem Int.toTextInjective ∀ (x y: Int) (same: x.toText = y.toText): x = y :=
  let read: Some x = Some y := calc Some x
    _ = x.toText.toInt := (Text.toIntToText x).flipped
    _ = y.toText.toInt := rewrite same
    _ = Some y := Text.toIntToText y
  Option.someInjective read

-- A number's digits split at a place: the digits of the quotient by a power
-- of ten, then the low digits.

--| The last `count` digits of `n`, the most significant first, with zeros
--| in front where `n` has fewer: `Nat.lowDigits 3 1205` is `[2, 0, 5]` and
--| `Nat.lowDigits 3 7` is `[0, 0, 7]`. They are the digits of
--| `n % 10 ^ count`, padded with zeros to `count` ([`Nat.lowDigitsMod`],
--| [`Nat.lowDigitsOfSmall`]).
def Nat.lowDigits: (count: Nat) → (n: Nat) → List Nat
  | Zero, _ => []
  | Succ count, n => Nat.lowDigits count (n / 10) ++ [n % 10]

--| There are `count` low digits, whatever the number.
theorem Nat.lengthLowDigits ∀ (count n: Nat): (Nat.lowDigits count n).length = count := match count with
  | Zero => byComputing
  | Succ count =>
    arithmetic [List.lengthAppend (Nat.lowDigits count (n / 10)) [n % 10], Nat.lengthLowDigits count (n / 10)]

--| The quotient by `10 ^ (k + 1)` is the quotient by `10 ^ k` of a tenth.
theorem Nat.divPowTenSucc ∀ (n k: Nat): n / Nat.pow 10 (Succ k) = n / 10 / Nat.pow 10 k :=
  let power := Nat.pow 10 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 9 k)
  Nat.divUnique n
    (Nat.pow 10 (Succ k))
    (n / 10 / power)
    (n / 10 % power * 10 + n % 10)
    (arithmetic [Nat.modLess (n / 10) power positive, Nat.modLess n 10 (Nat.succNotZero 9)])
    (calc n
      _ = n / 10 * 10 + (n % 10) := Nat.divModEq n 10
      _ = (n / 10 / Nat.pow 10 k * Nat.pow 10 k + (n / 10 % Nat.pow 10 k)) * 10 + (n % 10) :=
        Eq.cong (tenth => tenth * 10 + n % 10) (Nat.divModEq (n / 10) power)
      _ = n / 10 / Nat.pow 10 k * (Nat.pow 10 k * 10) + (n / 10 % Nat.pow 10 k * 10 + (n % 10)) := algebra)

--| The remainder by `10 ^ (k + 1)`: the remainder of a tenth by `10 ^ k`,
--| times ten, and the last digit.
theorem Nat.modPowTenSucc ∀ (n k: Nat): n % Nat.pow 10 (Succ k) = n / 10 % Nat.pow 10 k * 10 + n % 10 :=
  let power := Nat.pow 10 k
  let positive := Nat.nonzeroOfPos power (Nat.powSuccPos 9 k)
  Nat.modUnique n
    (Nat.pow 10 (Succ k))
    (n / 10 / power)
    (n / 10 % power * 10 + n % 10)
    (arithmetic [Nat.modLess (n / 10) power positive, Nat.modLess n 10 (Nat.succNotZero 9)])
    (calc n
      _ = n / 10 * 10 + (n % 10) := Nat.divModEq n 10
      _ = (n / 10 / Nat.pow 10 k * Nat.pow 10 k + (n / 10 % Nat.pow 10 k)) * 10 + (n % 10) :=
        Eq.cong (tenth => tenth * 10 + n % 10) (Nat.divModEq (n / 10) power)
      _ = n / 10 / Nat.pow 10 k * (Nat.pow 10 k * 10) + (n / 10 % Nat.pow 10 k * 10 + (n % 10)) := algebra)

--| A number over 9 has one more digit than its tenth.
theorem Nat.digitCountBig ∀ (n: Nat) (big: 9 < n): Nat.digitCount n = Succ (Nat.digitCount (n / 10)) :=
  calc Nat.digitCount n
    _ = (Nat.digitsAcc (n / 10) [n % 10]).length := Eq.cong List.length (Nat.digitsAccBig n [] big)
    _ = (List.append (Nat.digitsAcc (n / 10) []) [n % 10]).length :=
      Eq.cong List.length (Nat.digitsAccAppend (n / 10) [n % 10])
    _ = Succ (Nat.digitCount (n / 10)) := arithmetic [List.lengthAppend (Nat.digitsAcc (n / 10) []) [n % 10]]

--| A number's digits, split `places` from the end: the digits of its
--| quotient by `10 ^ places`, then its low digits ([`Nat.lowDigits`]). It
--| needs more digits than `places`: 7 split two from the end would be the
--| digits of 0, `[0]`, and then `[0, 7]`. By induction on `places`: a number
--| with over one digit is its tenth's digits and its last
--| ([`Nat.digitsAccBig`]), and the tenth splits one place sooner.
theorem Nat.digitsSplit ∀ (places n: Nat)
    (within: places < Nat.digitCount n):
    Nat.digitsAcc n [] = Nat.digitsAcc (n / Nat.pow 10 places) [] ++ Nat.lowDigits places n :=
  match places with
    | Zero => rewrite Nat.divOne n, List.appendNil (Nat.digitsAcc n [])
    | Succ k =>
      match small: Nat.leq n 9 with
        | True =>
          let one: Nat.digitCount n = 1 := Eq.cong List.length (Nat.digitsAccSmall n [] small)
          arithmetic
        | False =>
          let big: 9 < n := arithmetic
          let tenth: k < Nat.digitCount (n / 10) := arithmetic [Nat.digitCountBig n big]
          calc Nat.digitsAcc n []
            _ = Nat.digitsAcc (n / 10) [n % 10] := Nat.digitsAccBig n [] big
            _ = Nat.digitsAcc (n / 10) [] ++ [n % 10] := Nat.digitsAccAppend (n / 10) [n % 10]
            _ = (Nat.digitsAcc (n / 10 / Nat.pow 10 k) [] ++ Nat.lowDigits k (n / 10)) ++ [n % 10] :=
              Eq.cong (front => front ++ [n % 10]) (Nat.digitsSplit k (n / 10) tenth)
            _ = Nat.digitsAcc (n / 10 / Nat.pow 10 k) [] ++ (Nat.lowDigits k (n / 10) ++ [n % 10]) :=
              List.appendAssoc (Nat.digitsAcc (n / 10 / Nat.pow 10 k) []) (Nat.lowDigits k (n / 10)) [n % 10]
            _ = Nat.digitsAcc (n / Nat.pow 10 (Succ k)) [] ++ Nat.lowDigits (Succ k) n := rewrite Nat.divPowTenSucc n k

--| A number's text, split `places` from the end: the text of its quotient by
--| `10 ^ places`, then its low digits as characters, the digits of
--| `n % 10 ^ places` padded with zeros to `places`. `"1205"` two from the
--| end is `"12"` and `"05"`. The text must be longer than `places`
--| ([`Nat.digitsSplit`] says why). [`Nat.toTextSplitPadded`] says it with the
--| remainder's own text.
theorem Nat.toTextSplit ∀ (places n: Nat)
    (within: places < n.toText.length):
    n.toText.toList = (n / Nat.pow 10 places).toText.toList ++ (Nat.lowDigits places n).map Nat.digitChar :=
  let quotient := n / Nat.pow 10 places
  let digits: places < Nat.digitCount n := arithmetic [Nat.toTextLength n]
  calc n.toText.toList
    _ = List.map (Nat.digits n).toList Nat.digitChar := Char.toTextMap n
    _ = List.map (Nat.digitsAcc n []) Nat.digitChar := Eq.cong (ds => List.map ds Nat.digitChar) (Nat.digitsToList n)
    _ = List.map (Nat.digitsAcc quotient [] ++ Nat.lowDigits places n) Nat.digitChar :=
      Eq.cong (ds => List.map ds Nat.digitChar) (Nat.digitsSplit places n digits)
    _ = List.map (Nat.digitsAcc quotient []) Nat.digitChar ++ (Nat.lowDigits places n).map Nat.digitChar :=
      List.mapAppend (Nat.digitsAcc quotient []) (Nat.lowDigits places n) Nat.digitChar
    _ = quotient.toText.toList ++ (Nat.lowDigits places n).map Nat.digitChar :=
      rewrite Char.toTextMap quotient, Nat.digitsToList quotient

--| Every number leaves nothing over 1.
theorem Nat.modOne ∀ (n: Nat): n % 1 = 0 := Nat.modUnique n 1 n 0 byComputing arithmetic

--| A digit's character is `0`, after a number that is 0, exactly when the
--| two together are 0.
theorem Nat.digitCharZero ∀ (a b: Nat) (digit: b ≤ 9): ((a == 0) && (Nat.digitChar b == '0')) = (a * 10 + b == 0) :=
  match a with
    | Zero =>
      match b with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ b))))))))) => cases
    | Succ a => byComputing

--| A one-character list is all `0` when the character is.
theorem Nat.allZeroSingle ∀ (char: Char): [char].all (== '0') = (char == '0') := match is: char == '0' with
  | True => byComputing
  | False => byComputing

--| A number's low digits are all `0` exactly when it is a multiple of that
--| power of ten: the test that needs no power worked out. By induction on
--| `places`: the last digit is 0 and the tenth's low digits are, which is
--| the remainder by the next power ([`Nat.modPowTenSucc`]) being 0.
theorem Nat.lowDigitsAllZero ∀ (places n: Nat):
    ((Nat.lowDigits places n).map Nat.digitChar).all (== '0') = (n % Nat.pow 10 places == 0) :=
  match places with
    | Zero => rewrite Nat.modOne n
    | Succ k =>
      let last: n % 10 ≤ 9 := arithmetic [Nat.modLess n 10 (Nat.succNotZero 9)]
      calc ((Nat.lowDigits (Succ k) n).map Nat.digitChar).all (== '0')
        _ = ((Nat.lowDigits k (n / 10)).map Nat.digitChar ++ [Nat.digitChar (n % 10)]).all (== '0') :=
          Eq.cong (chars => List.all chars (== '0')) (List.mapAppend (Nat.lowDigits k (n / 10)) [n % 10] Nat.digitChar)
        _ = (((Nat.lowDigits k (n / 10)).map Nat.digitChar).all (== '0') && [Nat.digitChar (n % 10)].all (== '0')) :=
          List.allAppendBool ((Nat.lowDigits k (n / 10)).map Nat.digitChar) [Nat.digitChar (n % 10)] (== '0')
        _ = ((n / 10 % Nat.pow 10 k == 0) && (Nat.digitChar (n % 10) == '0')) :=
          rewrite Nat.lowDigitsAllZero k (n / 10), Nat.allZeroSingle (Nat.digitChar (n % 10))
        _ = (n / 10 % Nat.pow 10 k * 10 + n % 10 == 0) := Nat.digitCharZero (n / 10 % Nat.pow 10 k) (n % 10) last
        _ = (n % Nat.pow 10 (Succ k) == 0) := rewrite Nat.modPowTenSucc n k

--| `Nat.lowDigits 3 1205` is `[2, 0, 5]`, and a short number is padded.
theorem Nat.lowDigitsExample: Nat.lowDigits 3 1205 = [2, 0, 5] ∧ Nat.lowDigits 3 7 = [0, 0, 7] :=
  Both byComputing byComputing

--| [`Nat.toTextSplit`] as `List.splitAt` gives it: the characters of a
--| number's text, split `places` from the end, are those of its quotient
--| by `10 ^ places` and its low digits.
theorem Nat.toTextSplitAt ∀ (places n: Nat)
    (within: places < n.toText.length):
    n.toText.toList.splitAt (n.toText.length - places)
      = MkPair (n / Nat.pow 10 places).toText.toList ((Nat.lowDigits places n).map Nat.digitChar) :=
  let front := (n / Nat.pow 10 places).toText.toList
  let back := (Nat.lowDigits places n).map Nat.digitChar
  let cut := n.toText.length - places
  let split := Nat.toTextSplit places n within
  let frontLength: front.length = cut :=
    arithmetic [
      Eq.cong List.length split,
      List.lengthAppend front back,
      List.lengthMap (Nat.lowDigits places n) Nat.digitChar,
      Nat.lengthLowDigits places n
    ]
  calc n.toText.toList.splitAt cut
    _ = MkPair (List.take (front ++ back) cut) (List.drop (front ++ back) cut) :=
      Eq.cong (chars => MkPair (List.take chars cut) (List.drop chars cut)) split
    _ = MkPair front back :=
      rewrite List.takeAppendLength front back cut frontLength, List.dropAppendLength front back cut frontLength

--| The low digits of 0 are zeros.
theorem Nat.lowDigitsZero ∀ (count: Nat): Nat.lowDigits count 0 = List.replicate count 0 := match count with
  | Zero => byComputing
  | Succ k =>
    calc Nat.lowDigits (Succ k) 0
      _ = Nat.lowDigits k 0 ++ [0] := byComputing
      _ = List.replicate k 0 ++ List.replicate 1 0 := rewrite Nat.lowDigitsZero k
      _ = List.replicate (k + 1) 0 := (List.replicateAdd 0 k 1).flipped
      _ = List.replicate (Succ k) 0 := rewrite Nat.addOne k

--| The low digits are those of the remainder by that power of ten: nothing
--| above them matters.
theorem Nat.lowDigitsMod ∀ (count n: Nat): Nat.lowDigits count (n % Nat.pow 10 count) = Nat.lowDigits count n :=
  match count with
    | Zero => byComputing
    | Succ k =>
      let tenth := n / 10 % Nat.pow 10 k
      let last: n % 10 < 10 := Nat.modLess n 10 (Nat.succNotZero 9)
      let front: (tenth * 10 + n % 10) / 10 = tenth :=
        Nat.divUnique (tenth * 10 + n % 10) 10 tenth (n % 10) last byComputing
      let back: (tenth * 10 + n % 10) % 10 = n % 10 :=
        Nat.modUnique (tenth * 10 + n % 10) 10 tenth (n % 10) last byComputing
      rewrite Nat.modPowTenSucc n k, back, front, Nat.lowDigitsMod k (n / 10)

--| The low digits of a number with no more than `count` digits are its
--| digits, with zeros in front to `count`. There must be a place for the
--| digit of 0.
theorem Nat.lowDigitsOfSmall ∀ (count n: Nat)
    (some: 0 < count)
    (small: n < Nat.pow 10 count):
    Nat.lowDigits count n = List.replicate (count - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] :=
  match count with
    | Succ k =>
      match single: Nat.leq n 9 with
        | True =>
          let tenth: n / 10 = 0 := Nat.divUnique n 10 0 n arithmetic byComputing
          let last: n % 10 = n := Nat.modUnique n 10 0 n arithmetic byComputing
          let digits: Nat.digitsAcc n [] = [n] := Nat.digitsAccSmall n [] single
          let one: Nat.digitCount n = 1 := Eq.cong List.length digits
          calc Nat.lowDigits (Succ k) n
            _ = Nat.lowDigits k (n / 10) ++ [n % 10] := byComputing
            _ = List.replicate k 0 ++ [n] := rewrite last, tenth, Nat.lowDigitsZero k
            _ = List.replicate (Succ k - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] := rewrite one, digits
        | False =>
          let big: 9 < n := arithmetic
          let tenthSmall: n / 10 < Nat.pow 10 k := arithmetic
          let more: 0 < k := match k with
            | Zero => arithmetic
            | Succ _ => byComputing
          let zeros := List.replicate (k - Nat.digitCount (n / 10)) 0
          calc Nat.lowDigits (Succ k) n
            _ = Nat.lowDigits k (n / 10) ++ [n % 10] := byComputing
            _ = (zeros ++ Nat.digitsAcc (n / 10) []) ++ [n % 10] :=
              Eq.cong (front => front ++ [n % 10]) (Nat.lowDigitsOfSmall k (n / 10) more tenthSmall)
            _ = zeros ++ (Nat.digitsAcc (n / 10) [] ++ [n % 10]) :=
              List.appendAssoc zeros (Nat.digitsAcc (n / 10) []) [n % 10]
            _ = zeros ++ Nat.digitsAcc n [] :=
              Eq.cong
                (digits => zeros ++ digits)
                (Eq.trans (Nat.digitsAccBig n [] big) (Nat.digitsAccAppend (n / 10) [n % 10])).flipped
            _ = List.replicate (Succ k - Nat.digitCount n) 0 ++ Nat.digitsAcc n [] := rewrite Nat.digitCountBig n big

--| A number's text split `places` from the end, in texts alone: the text of
--| its quotient by `10 ^ places`, then the text of its remainder with `0`s
--| in front to `places` characters. `"1205"` two from the end is `"12"` and
--| `"0" ++ "5"`. For no places at all the second part is empty, and the
--| text of the remainder, `"0"`, isn't, so there is at least one place;
--| [`Nat.toTextSplit`] needs no such condition.
theorem Nat.toTextSplitPadded ∀ (places n: Nat)
    (some: 0 < places)
    (within: places < n.toText.length):
    n.toText.toList
      = (n / Nat.pow 10 places).toText.toList
        ++ (List.replicate (places - (n % Nat.pow 10 places).toText.length) '0'
          ++ (n % Nat.pow 10 places).toText.toList) :=
  let rest := n % Nat.pow 10 places
  let small: rest < Nat.pow 10 places :=
    Nat.modLess n (Nat.pow 10 places) (Nat.nonzeroOfPos (Nat.pow 10 places) (Nat.powSuccPos 9 places))
  let zeros := List.replicate (places - Nat.digitCount rest) 0
  let low: (Nat.lowDigits places n).map Nat.digitChar
    = List.replicate (places - rest.toText.length) '0' ++ rest.toText.toList :=
    calc (Nat.lowDigits places n).map Nat.digitChar
      _ = (Nat.lowDigits places rest).map Nat.digitChar := rewrite Nat.lowDigitsMod places n
      _ = (zeros ++ Nat.digitsAcc rest []).map Nat.digitChar :=
        Eq.cong (digits => List.map digits Nat.digitChar) (Nat.lowDigitsOfSmall places rest some small)
      _ = zeros.map Nat.digitChar ++ (Nat.digitsAcc rest []).map Nat.digitChar :=
        List.mapAppend zeros (Nat.digitsAcc rest []) Nat.digitChar
      _ = List.replicate (places - rest.toText.length) '0' ++ rest.toText.toList :=
        rewrite List.mapReplicate (places - Nat.digitCount rest) 0 Nat.digitChar,
            Nat.toTextLength rest,
            Char.toTextMap rest,
            Nat.digitsToList rest
  Eq.trans (Nat.toTextSplit places n within) (Eq.cong (back => (n / Nat.pow 10 places).toText.toList ++ back) low)
