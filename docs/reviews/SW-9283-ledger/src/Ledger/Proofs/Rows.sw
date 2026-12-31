-- Each line that `ledger print` writes is read as what it was written from.
namespace Ledger.Proofs
import Ledger (..)
import Std (Bool, Char, Date, Eq, List, Nat, Parse, Text, byDecision)

theorem runsMark ∀ [a: Type] (input rest: List Char) (value: a) (next: Parse.Mark Char → {Parse Char} a)
    (each: ∀ (mark: Parse.Mark Char) => Parse.RunsOn (() => next mark) input rest value):
    Parse.RunsOn (() => next (Parse.mark())) input rest value :=
  state => each state.at state

theorem runsPeek ∀ [a: Type] (input rest: List Char) (value: a) (next: Option Char → {Parse Char} a)
    (each: Parse.RunsOn (() => next input.head) input rest value):
    Parse.RunsOn (() => next (Parse.peek())) input rest value :=
  state restIs honest => rewrite <- (Eq.cong .head restIs) at each then each state restIs honest

theorem runsTakeWhile ∀ (passes: Char → Bool) (taken rest: List Char) (all: taken.all passes)
    (stops: rest.takeWhile passes = []):
    Parse.RunsOn (() => Parse.takeWhile passes) (taken ++ rest) rest (Text.fromList taken) :=
  Parse.runsOnMap Text.fromList (Parse.runsOnSpan passes taken rest all stops)

--| `word` reads a word up to `rest`, if that is where the word ends.
theorem runsWord ∀ [a: Type] (what: Text) (read: Text → Option a) (text: Text) (rest: List Char)
    (value: a) (oneWord: isWord text.toList)
    (ends: rest.takeWhile (c => !c.isWhitespace) = [])
    (reads: read text = Some value):
    Parse.RunsOn (() => word what read) (text.toList ++ rest) rest value :=
  let all: text.toList.all (c => !c.isWhitespace) :=
    List.allImpliesBool _ isWordChar _ (_ good => good.read.left) oneWord.read.right
  runsMark _ _ _ _ (mark =>
    Parse.runsOnThen
      (Parse.runsTakeWhile1 what _ text.toList rest oneWord.read.left.read.read all ends)
      (rewrite Text.fromToList, reads then Parse.runsOnDone byComputing byComputing))

theorem rowOfNothing: Row.read "" = Ok Nothing := byComputing

theorem rowOf ∀ (line: Text) (value: Row) (runs: Parse.RunsOn row line.toList [] value): Row.read line = Ok value :=
  rewrite Parse.runsWhole line.toList row value (rewrite List.appendNil then runs)

theorem wordStarts ∀ (first: Char) (more: List Char) (word: isWord [first, ..more]):
    (first == ';') = False ∧ isBlank first = False :=
  let char := word.read.right.read.left
  let blank: isBlank first = False := match blank: isBlank first with
    | False => byComputing
    | True =>
      match blank.read with
        | Inl space => rewrite space.read at char then byFacts
        | Inr tab => rewrite tab.read at char then byFacts
  Both char.read.right.read blank

--| `word` at the end of a line.
theorem runsLastWord ∀ [a: Type] (what: Text) (read: Text → Option a) (text: Text)
    (value: a) (oneWord: isWord text.toList)
    (reads: read text = Some value):
    Parse.RunsOn (() => word what read) text.toList [] value :=
  let runs := runsWord what read text [] value oneWord byComputing reads
  rewrite List.appendNil at runs then runs

--| Looking ahead where there is something to see.
theorem runsPeekSome ∀ [a: Type] (input rest: List Char) (value: a) (next: Option Char → {Parse Char} a)
    (some: input ≠ [])
    (each: ∀ (c: Char) => Parse.RunsOn (() => next (Some c)) input rest value):
    Parse.RunsOn (() => next (Parse.peek())) input rest value :=
  runsPeek input rest value next
    (match input with
      | [] => (some byComputing).impossible
      | [c, .._] => each c)

theorem noSpaces: Parse.RunsOn Parse.spaces [] [] () := Parse.runsSpaces [] [] byComputing byComputing

--| Which part of `row` reads a line that starts with a word after `indent`.
theorem runsRow ∀ (indent rest: List Char) (text: Text) (value: Row)
    (blank: indent.all isBlank) (oneWord: isWord text.toList)
    (next: Parse.RunsOn
      (() => if Text.fromList indent == "" then heading() else draft ((Text.fromList indent).length + 1))
      (text.toList ++ rest)
      []
      value):
    Parse.RunsOn row (indent ++ (text.toList ++ rest)) [] value :=
  match chars: text.toList with
    | [] => byFacts
    | [first, ..more] =>
      let starts := wordStarts first more oneWord
      Parse.runsOnThen
        (runsTakeWhile isBlank indent ([first, ..more] ++ rest) blank (rewrite starts.right))
        (runsPeek _ _ _ _ (rewrite starts.left then next))

theorem afterSpace ∀ (text: Text) (rest: List Char) (oneWord: isWord text.toList):
    (text.toList ++ rest).takeWhile Parse.isSpace = [] :=
  match chars: text.toList with
    | [] => byFacts
    | [first, ..more] => rewrite (wordStarts first more oneWord).right

theorem runsDeclaration ∀ (account: Account):
    Parse.RunsOn heading ("account".toList ++ ([' '] ++ account.text.toList)) [] (Declares account) :=
  let stops := afterSpace account.text [] (accountIsWord account)
  let runs :=
    runsLastWord "an account such as assets:bank" Account.read account.text account
      (accountIsWord account)
      (accountReads account)
  rewrite List.appendNil at stops then
    Parse.runsOnThen
      (runsWord _ startOfLine "account" ([' '] ++ account.text.toList) None byComputing byComputing byComputing)
      (Parse.runsOnThen
        (Parse.runsSpaces1 [' '] account.text.toList byDecision byComputing stops)
        (Parse.runsOnThen runs (Parse.runsOnThen noSpaces (Parse.runsOnDone byComputing byComputing))))

theorem descriptionStarts ∀ (text: Text) (described: isDescription text): text.toList.takeWhile isBlank = [] :=
  match text with
    | MkText [] => byComputing
    | MkText [first, ..more] =>
      let trimmed: (Text.fromList [first, ..more]).trim = Text.fromList [first, ..more] :=
        described.read.right.read.left.read
      let shorter := Text.lengthTrim (Text.fromList more)
      match blank: isBlank first with
        | False => byComputing
        | True =>
          let skipped: (Text.fromList [first, ..more]).trim = (Text.fromList more).trim := match blank.read with
            | Inl space => rewrite space.read
            | Inr tab => rewrite tab.read
          rewrite skipped at trimmed then rewrite trimmed at shorter then arithmetic [shorter]

theorem startsWithDate ∀ (date: Date)
    (dated: Date.read date.text = Some date):
    startOfLine date.text = Some (Some date) :=
  match same: date.text == "account" with
    | True => rewrite same.read at dated then byFacts
    | False => rewrite dated

theorem runsDescribed ∀ (start: Parse.Mark Char) (text: Text) (good: isDescription text):
    Parse.RunsOn (() => described start (Text.fromList text.toList).trim) [] [] text :=
  let trimmed: (Text.fromList text.toList).trim = text := good.read.right.read.left.read
  rewrite trimmed, good then Parse.runsOnDone byComputing byComputing

theorem runsDescription ∀ (text: Text) (described: isDescription text):
    Parse.RunsOn Ledger.description ([' '] ++ text.toList) [] text :=
  let all := Parse.runsOnSpan (_ => True) text.toList [] (List.allTrue _ _ (_ => byComputing)) byComputing
  rewrite List.appendNil at all then
    Parse.runsOnThen
      (Parse.runsTakeWhile1 "a description" isBlank
        [' ']
        text.toList
        byDecision
        byComputing
        (descriptionStarts text described))
      (runsMark _ _ _ _ (mark =>
        Parse.runsOnThen
          [j := taken => Ledger.described mark (Text.fromList taken).trim]
          all
          (runsDescribed mark text described)))

theorem runsOpening ∀ (entry: Entry):
    Parse.RunsOn heading
      (entry.date.text.toList ++ ([' '] ++ entry.description.toList))
      []
      (Opens entry.date entry.description) :=
  Parse.runsOnThen
    (runsWord _ startOfLine entry.date.text
      ([' '] ++ entry.description.toList)
      (Some entry.date)
      (dateIsWord entry.date entry.dated)
      byComputing
      (startsWithDate entry.date entry.dated))
    (Parse.runsOnMap (Opens entry.date) (runsDescription entry.description entry.described))

theorem letterIsWordChar ∀ (c: Char) (letter: isCapital c): isWordChar c :=
  let none: (65 ..< 91).all (code => !Char.isWhitespaceCode code && code != ';'.toNat) := byComputing
  let here :=
    none.read c.toNat ((List.memRange c.toNat 65 91).backward (Both letter.read.left (arithmetic [letter.read.right])))
  Both here.read.left here.read.right

theorem codeIsWord ∀ (code: Text) (coded: isCode code): isWord code.toList :=
  Both
    (match code with
      | MkText [] => byFacts
      | MkText [_, .._] => byComputing)
    (List.allImpliesBool _ isCapital _ letterIsWordChar coded.read.right)

theorem runsCurrency ∀ (currency: Currency) (coded: isCode currency.code):
    Parse.RunsOn Ledger.currency currency.code.toList [] currency :=
  let reads: Currency.read currency.code = Some currency := match currency with
    | { code, coded = _ } =>
      match known: isCode code with
        | True => byComputing
  let letters: currency.code.toList.all isWordChar :=
    List.allImpliesBool _ isCapital _ letterIsWordChar (coded.read.right)
  let some: currency.code.toList ≠ [] := empty =>
    let blank: currency.code = "" := Text.ext _ _ empty
    rewrite blank at coded then byFacts
  runsPeekSome _ _ _ _ some (_ =>
    Parse.runsOnThen
      (runsLastWord _ Currency.read currency.code currency (Both some letters) reads)
      (Parse.runsOnThen noSpaces (Parse.runsOnDone byComputing byComputing)))

theorem noCurrency: Parse.RunsOn Ledger.currency [] [] Currency.none :=
  runsPeek [] [] Currency.none _ (Parse.runsOnDone byComputing byComputing)

theorem amountShape ∀ (money: Money) (currency: Currency)
    (named: currency.code ≠ ""):
    ({ money, currency }: Amount).text.toList = money.text.toList ++ ([' '] ++ currency.code.toList) :=
  match plain: currency.code == "" with
    | True => (named plain.read).impossible
    | False => byComputing

theorem amountStarts ∀ (money: Money) (currency: Currency):
    ({ money, currency }: Amount).text.toList.takeWhile Parse.isSpace = [] :=
  if plain: currency.code = "" then
    let starts := afterSpace money.text [] (moneyIsWord money)
    let shape: ({ money, currency }: Amount).text.toList = money.text.toList := rewrite plain
    rewrite List.appendNil at starts then rewrite shape then starts
  else
    rewrite amountShape money currency plain then
      afterSpace money.text ([' '] ++ currency.code.toList) (moneyIsWord money)

theorem wordNotEmpty ∀ (text: Text) (rest: List Char) (oneWord: isWord text.toList): text.toList ++ rest ≠ [] :=
  match chars: text.toList with
    | [] => byFacts
    | [_, .._] => none => byFacts

theorem runsPlainAmount ∀ (money: Money):
    Parse.RunsOn Ledger.amount money.text.toList [] (Some { money, currency = Currency.none }) :=
  let word := moneyIsWord money
  let runs := runsLastWord "an amount such as 120.00" Money.read money.text money word (moneyReads money)
  let some := wordNotEmpty money.text [] word
  runsPeekSome _ _ _ _ (rewrite List.appendNil at some then some) (_ =>
    Parse.runsOnThen runs
      (Parse.runsOnThen noSpaces (Parse.runsOnMap (currency => Some { money, currency }) noCurrency)))

theorem runsNamedAmount ∀ (money: Money) (currency: Currency) (coded: isCode currency.code):
    Parse.RunsOn Ledger.amount (money.text.toList ++ ([' '] ++ currency.code.toList)) [] (Some { money, currency }) :=
  let word := moneyIsWord money
  let codeStarts := afterSpace currency.code [] (codeIsWord currency.code coded)
  let runs :=
    runsWord "an amount such as 120.00" Money.read money.text
      ([' '] ++ currency.code.toList)
      money
      word
      byComputing
      (moneyReads money)
  rewrite List.appendNil at codeStarts then
    runsPeekSome _ _ _ _ (wordNotEmpty money.text _ word) (_ =>
      Parse.runsOnThen runs
        (Parse.runsOnThen
          (Parse.runsSpaces [' '] currency.code.toList byComputing codeStarts)
          (Parse.runsOnMap (currency => Some { money, currency }) (runsCurrency currency coded))))

theorem runsAmount ∀ (money: Money) (currency: Currency):
    Parse.RunsOn Ledger.amount ({ money, currency }: Amount).text.toList [] (Some { money, currency }) :=
  if plain: currency.code = "" then
    let shape: ({ money, currency }: Amount).text.toList = money.text.toList := rewrite plain
    let none: currency = Currency.none := Currency.ext currency Currency.none plain
    rewrite shape, none then runsPlainAmount money
  else
    let coded: isCode currency.code := match currency.coded with
      | Inl blank => (plain blank.read).impossible
      | Inr code => code
    rewrite amountShape money currency plain then runsNamedAmount money currency coded

theorem runsDraft ∀ (posting: Posting):
    let amount: Amount := { money = posting.amount, currency = posting.currency }
    Parse.RunsOn
      (() => draft 3)
      (posting.account.text.toList ++ ([' ', ' '] ++ amount.text.toList))
      []
      (Posts { account = posting.account, amount = Some amount, column = 3 }) :=
  let amount: Amount := { money = posting.amount, currency = posting.currency }
  Parse.runsOnThen
    (runsWord _ Account.read posting.account.text
      ([' ', ' '] ++ amount.text.toList)
      posting.account
      (accountIsWord posting.account)
      byComputing
      (accountReads posting.account))
    (Parse.runsOnThen
      (Parse.runsSpaces [' ', ' '] amount.text.toList byComputing (amountStarts posting.amount posting.currency))
      (Parse.runsOnThen (runsAmount posting.amount posting.currency) (Parse.runsOnDone byComputing byComputing)))
