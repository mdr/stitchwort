-- Texts that read back as what they were written from.
namespace Ledger.Proofs
import Ledger (..)
import Std (Char, Date, Bool, Eq, Int, List, Nat, NonEmptyList, Parse, Text, byDecision)

def without (separator: Char) (chars: List Char): Bool := chars.all (!= separator)

theorem splitPlain ∀ (separator: Char) (chars: List Char) (plain: without separator chars):
    Text.splitChars separator chars = (chars, []) :=
  match chars with
    | [] => byComputing
    | [char, ..rest] =>
      let ih := splitPlain separator rest plain.read.right
      let other: (char == separator) = False := plain.read.left.read
      rewrite Text.splitChars.eq2, other, ih

theorem splitAt ∀ (separator: Char) (chars more: List Char) (plain: without separator chars):
    let others := Text.splitChars separator more
    Text.splitChars separator (chars ++ [separator] ++ more) = (chars, [others.fst, ..others.snd]) :=
  match chars with
    | [] =>
      let itself: (separator == separator) = True := byDecision
      rewrite Text.splitChars.eq2, itself
    | [char, ..rest] =>
      let ih := splitAt separator rest more plain.read.right
      let other: (char == separator) = False := plain.read.left.read
      rewrite Text.splitChars.eq2, other, ih

theorem joinedSplits ∀ (separator: Char) (name: Text)
    (names: List Text) (plain: ∀ (x ∈ [name, ..names]) => without separator x.toList):
    (Text.joinWith [name, ..names] (Text.fromList [separator])).splitList separator = [name, ..names] :=
  match names with
    | [] =>
      rewrite Text.joinWithSingle then
        calc name.splitList separator
          _ = Text.splitTexts (Text.splitChars separator name.toList) := byComputing
          _ = [name] := rewrite splitPlain separator name.toList (plain name (Inl byComputing))
    | [next, ..rest] =>
      let ih := joinedSplits separator next rest (x among => plain x (Inr among))
      let joined := (Text.joinWith [next, ..rest] (Text.fromList [separator])).toList
      calc (Text.joinWith [name, next, ..rest] (Text.fromList [separator])).splitList separator
        _ = Text.splitTexts (Text.splitChars separator (name.toList ++ [separator] ++ joined)) := byComputing
        _ = [name, ..Text.splitTexts (Text.splitChars separator joined)] :=
          rewrite splitAt separator name.toList joined (plain name (Inl byComputing))
        _ = [name, next, ..rest] := Eq.cong (found => [name, ..found]) ih

--| A text that reads as a number is digits, at least one.
theorem numberIsDigits ∀ (text: Text) (n: Nat)
    (reads: text.toNat = Some n):
    text.toList ≠ [] ∧ text.toList.all Parse.isDigit :=
  let known: (Text.fromList text.toList).toNat = Some n := reads
  rewrite Text.toNatDigits at known then
    match digits: (text.toList ≠ [] ∧ text.toList.all Parse.isDigit: Bool) with
      | True => Both digits.read.left.read.read digits.read.right

theorem twoDigits ∀ (n: Nat)
    (small: n < 100):
    (n.toText.padLeft 2 '0').toNat = Some n
      ∧ (n.toText.padLeft 2 '0').length = 2
      ∧ (n.toText.padLeft 2 '0').toList.all Parse.isDigit :=
  let all: (0 ..< 100).all (n =>
    (n.toText.padLeft 2 '0').toNat == Some n
      && (n.toText.padLeft 2 '0').length == 2
      && (n.toText.padLeft 2 '0').toList.all Parse.isDigit) :=
    byComputing
  let here := (all.read n ((List.memRange n 0 100).backward (Both arithmetic small))).read
  Both here.left.read (Both here.right.read.left.read here.right.read.right)

--| A character of an account, an amount or a date: it neither ends a word nor starts a comment.
def isWordChar (c: Char): Bool := !c.isWhitespace && c != ';'

def isWord (chars: List Char): Bool := chars != [] && chars.all isWordChar

theorem digitIsWordChar ∀ (c: Char) (digit: Parse.isDigit c): isWordChar c :=
  let none: (48 ..< 58).all (code => !Char.isWhitespaceCode code && code != ';'.toNat) := byComputing
  let here :=
    none.read c.toNat ((List.memRange c.toNat 48 58).backward (Both digit.read.left (arithmetic [digit.read.right])))
  Both here.read.left here.read.right

theorem nameIsWordChar ∀ (c: Char) (named: isNameChar c): isWordChar c :=
  Both named.read.left named.read.right.read.right

theorem nameIsPlain ∀ (c: Char) (named: isNameChar c): ((c != ':'): Bool) := named.read.right.read.left

theorem joinedNames ∀ (names: List Text) (named: names.all (.all isNameChar)):
    (names.joinWith ":").toList.all isWordChar :=
  match names with
    | [] => byComputing
    | [name] => rewrite Text.joinWithSingle then List.allImpliesBool _ isNameChar _ nameIsWordChar named.read.left
    | [name, next, ..rest] =>
      let ih := joinedNames [next, ..rest] named.read.right
      let first: name.toList.all isWordChar := List.allImpliesBool _ isNameChar _ nameIsWordChar named.read.left
      let joined := ([next, ..rest].joinWith ":").toList
      let shape: ([name, next, ..rest].joinWith ":").toList = name.toList ++ [':', ..joined] := byComputing
      rewrite shape then List.allAppendTrue name.toList [':', ..joined] isWordChar first (Both byComputing ih)

theorem accountReads ∀ (account: Account): Account.read account.text = Some account := match account with
  | { path, named } =>
    match backwards: path.reverse with
      | [] =>
        let empty: path = [] := List.reverseInjective path [] backwards
        let some := named.read.left
        rewrite empty at some then arithmetic [some]
      | [name, ..names] =>
        let split: (([name, ..names].joinWith ":").split ':').toList = [name, ..names] :=
          joinedSplits ':' name names (x among =>
            let within: x ∈ path := (List.memReverse x path).forward (rewrite backwards then among)
            List.allImpliesBool _ isNameChar _ nameIsPlain (named.read.right.read x within).read.right)
        let whole: [name, ..names].reverse = path := rewrite <- backwards, List.reverseReverse
        calc Account.read ([name, ..names].joinWith ":")
          _ = Account.of (([name, ..names].joinWith ":").split ':').toList.reverse := byComputing
          _ = Account.of path := rewrite split, whole
          _ = Some { path, named } := match ok: isPath path with
            | True => byComputing

theorem accountIsWord ∀ (account: Account): isWord account.text.toList :=
  let every: account.path.reverse.all (.all isNameChar) :=
    List.allReverseTrue
      (.all isNameChar)
      account.path
      (List.allImpliesBool _
        (name => name != "" && name.all isNameChar) _
        (_ good => good.read.right)
        account.named.read.right)
  let word := joinedNames account.path.reverse every
  let filled: account.text.toList ≠ [] := empty =>
    let blank: account.text = "" := Text.ext _ _ empty
    let reads := accountReads account
    rewrite blank at reads then byFacts
  Both filled word

theorem digitIsPlain ∀ (c: Char) (digit: Parse.isDigit c): ((c != '.'): Bool) := byFacts then ?

theorem penceReads ∀ (pence: Nat): penceOf (penceText pence) = Some pence :=
  let whole := (pence / 100).toText
  let part := (pence % 100).toText.padLeft 2 '0'
  let small := twoDigits (pence % 100) arithmetic
  let split: (penceText pence).splitList '.' = [whole, part] := joinedSplits '.' whole [part] (x among =>
    match among with
      | Inl isWhole =>
        rewrite <- isWhole then
          List.allImpliesBool _ _ _ digitIsPlain (numberIsDigits whole _ (Text.toNatToText _)).right
      | Inr (Inl isPart) => rewrite <- isPart then List.allImpliesBool _ _ _ digitIsPlain small.right.right
      | Inr (Inr none) => none.impossible)
  calc penceOf (penceText pence)
    _ = (match [whole, part] with
        | [pounds] => pounds.toNat.map (* 100)
        | [pounds, pence] =>
          let whole <- pounds.toNat
          let part <- if pence.length == 2 then pence.toNat else None
          Some (whole * 100 + part)
        | _ => None) := rewrite Text.splitToList, split
    _ = Some pence := rewrite small.left, small.right.left, Text.toNatToText then Eq.cong Some arithmetic

theorem moneyReads ∀ (money: Money): Money.read money.text = Some money :=
  let reads := penceReads money.value.natAbs
  match sign: money.value < 0 with
    | True =>
      calc Money.read ("-" ++ penceText money.value.natAbs)
        _ = (penceOf (penceText money.value.natAbs)).map (pence => Money (-pence.toInt)) := byComputing
        _ = Some money := rewrite reads then Eq.cong Some arithmetic
    | False =>
      let digits := numberIsDigits (money.value.natAbs / 100).toText _ (Text.toNatToText _)
      let unsigned: Text.stripPrefixChars ['-'] (penceText money.value.natAbs).toList = None :=
        Parse.digitsNotSign '-' _
          ['.', ..(money.value.natAbs % 100).toText.padLeft 2 '0' |> .toList]
          digits.left
          digits.right
          byComputing
      rewrite Money.read.eq2 (penceText money.value.natAbs) (rest same => rewrite same at unsigned then byFacts),
          reads then
        Eq.cong Some arithmetic

--| Digits between other characters of a word are still a word.
theorem digitsAreWord ∀ (chars: List Char) (digits: chars.all Parse.isDigit): chars.all isWordChar :=
  List.allImpliesBool chars Parse.isDigit isWordChar digitIsWordChar digits

theorem moneyIsWord ∀ (money: Money): isWord money.text.toList :=
  let filled: money.text.toList ≠ [] := empty =>
    let blank: money.text = "" := Text.ext _ _ empty
    let reads := moneyReads money
    rewrite blank at reads then byFacts
  let pence := (n: Nat) =>
    let whole := digitsAreWord _ (numberIsDigits (n / 100).toText _ (Text.toNatToText _)).right
    let part := digitsAreWord _ (twoDigits (n % 100) arithmetic).right.right
    (List.allAppendTrue _
      ['.', ..((n % 100).toText.padLeft 2 '0').toList]
      isWordChar
      whole
      (Both byComputing part): (penceText n).toList.all isWordChar)
  match sign: money.value < 0 with
    | True => Both filled (List.allAppendTrue ['-'] _ isWordChar byComputing (pence money.value.natAbs))
    | False => Both filled (pence money.value.natAbs)

theorem digitCharIsDigit ∀ (digit: Nat): Parse.isDigit digit.digitChar := match digit with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => byComputing
  | _ => byComputing

theorem twoDigitsAreDigits ∀ (n: Nat): (Date.twoDigits n).all Parse.isDigit := x among =>
  match among with
    | Inl same => rewrite <- same then digitCharIsDigit (n / 10)
    | Inr (Inl same) => rewrite <- same then digitCharIsDigit (n % 10)
    | Inr (Inr none) => none.impossible

theorem yearIsDigits ∀ (year: Nat): (Date.yearDigits year).all Parse.isDigit :=
  if small: year ≤ 9999 then
    rewrite (Date.yearDigits.eq.ifTrue year small) then
      List.allAppendTrue _ _ _ (twoDigitsAreDigits _) (twoDigitsAreDigits _)
  else
    rewrite (Date.yearDigits.eq.ifFalse year (Bool.falseOfNotTrue _ small)) then
      (numberIsDigits year.toText _ (Text.toNatToText _)).right

theorem civilIsWord ∀ (year month day: Nat): (Date.civilText year.toInt month day).toList.all isWordChar :=
  let shape: (Date.civilText year.toInt month day).toList
    = Date.yearDigits year ++ (['-'] ++ Date.twoDigits month ++ (['-'] ++ Date.twoDigits day)) :=
    byComputing
  let dashed := (n: Nat) =>
    List.allAppendTrue
      ['-']
      (Date.twoDigits n)
      isWordChar
      byComputing
      (digitsAreWord (Date.twoDigits n) (twoDigitsAreDigits n))
  rewrite shape then
    List.allAppendTrue
      (Date.yearDigits year) _
      isWordChar
      (digitsAreWord _ (yearIsDigits year))
      (List.allAppendTrue
        (['-'] ++ Date.twoDigits month)
        (['-'] ++ Date.twoDigits day)
        isWordChar
        (dashed month)
        (dashed day))

theorem dateIsWord ∀ (date: Date) (dated: Date.read date.text = Some date): isWord date.text.toList :=
  let filled: date.text.toList ≠ [] := empty =>
    let blank: date.text = "" := Text.ext _ _ empty
    rewrite blank at dated then byFacts
  match Date.civilTextOfRead date.text date dated with
    | (year, month, day, both) =>
      let word := civilIsWord year month day
      rewrite both.right at word then Both filled word
