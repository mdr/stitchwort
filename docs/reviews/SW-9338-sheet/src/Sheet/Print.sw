-- What is proved about printing a formula: it reads back as itself.
namespace Sheet.Print
import Sheet (..)
import Sheet.Read (
  atom,
  call,
  cell,
  comparison,
  decimal,
  formula as readFormula,
  operator,
  product,
  range as readRange,
  signed,
  sum,
  symbol,
  words
)
import Sheet.Names (capital, cellReads, declinesMark, nameReads, runsEnsure, runsMark)
import Sheet.Words (wordsReads)
import Sheet.Decimals (pointReads)
import Std (Char, Eq, Fail, List, Nat, NonEmptyList, Parse, Result, Text)

--| What the proof covers: every formula whose ranges go from their top left to
--| their bottom right, as those that are read do.
def Fine (formula: Formula): Prop := match formula with
  | Number _ | Words _ | Ref _ => True
  | Negate inner => Fine inner
  | Binary _ left right => Fine left ∧ Fine right
  | If condition yes no => Fine condition ∧ Fine yes ∧ Fine no
  | Round inner places => Fine inner ∧ Fine places
  | Summarise _ range => range.first.row ≤ range.last.row ∧ range.first.column ≤ range.last.column

--| Whether a formula printed at `level` can be followed by `char`.
def canFollow (level: Nat) (char: Char): Bool := match char with
  | ')' | ',' => True
  | '=' | '<' | '>' => 1 <= level
  | '+' | '-' => 2 <= level
  | '*' | '/' => 3 <= level
  | _ => False

def Ends (level: Nat) (rest: List Char): Prop := match rest with
  | [] => True
  | [char, .._] => canFollow level char = True

def ReadsAt (parser: () → {Parse Char} Formula) (level room: Nat) (formula: Formula): Prop :=
  ∀ (blanks rest: List Char) => blanks.all Parse.isSpace = True
    → Ends level rest
    → ((formula.textAt level).toList ++ blanks).length ≤ room
    → Parse.Runs parser ((formula.textAt level).toList ++ blanks) rest formula

theorem followsNoSpace ∀ (level: Nat) (char: Char) (space: Parse.isSpace char = True): canFollow level char = False :=
  match char with
    | ')' | ',' | '=' | '<' | '>' | '+' | '-' | '*' | '/' => (match space with | ())
    | _ => byComputing

theorem endsSpaces ∀ (level: Nat) (rest: List Char) (ends: Ends level rest): rest.takeWhile Parse.isSpace = [] :=
  match rest with
    | [] => byComputing
    | [char, ..more] =>
      match space: Parse.isSpace char with
        | True => (match (followsNoSpace level char space).flipped.trans ends with | ())
        | False => byComputing

theorem followsLooser ∀ (level: Nat) (char: Char)
    (follows: canFollow level char = True):
    canFollow (level + 1) char = True :=
  match char with
    | ')' | ',' => byComputing
    | '=' | '<' | '>' | '+' | '-' | '*' | '/' => arithmetic

theorem endsLooser ∀ (level: Nat) (rest: List Char) (ends: Ends level rest): Ends (level + 1) rest := match rest with
  | [] => byComputing
  | [char, .._] => followsLooser level char ends

theorem textPlain ∀ (operator: Operator) (left right: Formula) (level: Nat)
    (same: operator.level = level)
    (positive: 1 ≤ level):
    ((Binary operator left right).textAt level).toList
      = (left.textAt level).toList ++ [' ', ..operator.symbol.toList ++ [' ', ..(right.textAt (level + 1)).toList]] :=
  rewrite same.flipped at positive then
    rewrite same.flipped then match operator with | Plus | Minus | Times | DividedBy => byComputing

theorem textBrackets ∀ (operator: Operator) (left right: Formula) (level: Nat)
    (tight: operator.level < level):
    ((Binary operator left right).textAt level).toList
      = ['(', ..((Binary operator left right).textAt 0).toList ++ [')']] :=
  rewrite Formula.textAt.eq5, tight

theorem numberStarts ∀ (decimal: Decimal):
    ∃ (first: Char) => ∃ (others: List Char) => "${decimal}".toList = [first, ..others] ∧ Parse.isDigit first = True :=
  let start: ∀ (number: Nat) (more: List Char) => ∃ (first: Char) => ∃ (others: List Char) => number.toText.toList
    ++ more
    = [first, ..others]
    ∧ Parse.isDigit first = True :=
    number more =>
      let all := Nat.toTextAllDigits number
      match digits: number.toText.toList with
        | [] => (Nat.toTextNotEmpty number digits).impossible
        | [first, ..others] => (first, others ++ more, byComputing, all.left)
  match whole: decimal.places == 0 with
    | True =>
      let (first, others, text, digit) := start decimal.digits []
      (first, others, (rewrite List.appendNil at text then text), digit)
    | False => start (decimal.digits / Nat.pow 10 decimal.places) _

theorem cellStarts ∀ (cell: Cell):
    ∃ (first: Char) => ∃ (others: List Char) => "${cell}".toList = [first, ..others] ∧ first.isAsciiUppercase = True :=
  let (_, all, some) := nameReads cell.column
  match name: (columnName cell.column).toList with
    | [] => (some name).impossible
    | [first, ..others] => (first, others ++ (cell.row + 1).toText.toList, byComputing, all.left)

theorem digitNotSpace ∀ (char: Char) (digit: Parse.isDigit char = True): Parse.isSpace char = False := match char with
  | '0' | '1' | '2' | '3' | '4' | '5' | '6' | '7' | '8' | '9' => byComputing
  | _ => arithmetic

theorem startsClean ∀ (formula: Formula) (level: Nat) (more: List Char):
    ((formula.textAt level).toList ++ more).takeWhile Parse.isSpace = [] :=
  match formula with
    | Number decimal =>
      let (first, others, starts, digit) := numberStarts decimal
      let clean: Parse.isSpace first = False := digitNotSpace first digit
      rewrite (starts: ((Number decimal).textAt level).toList = [first, ..others]), clean
    | Ref cell =>
      let (first, others, starts, letter) := cellStarts cell
      let clean: Parse.isSpace first = False := (capital first letter).right.left
      rewrite (starts: ((Ref cell).textAt level).toList = [first, ..others]), clean
    | Words _ | Negate _ | If _ _ _ | Round _ _ => byComputing
    | Summarise summary _ => (match summary with | Sum | Min | Max => byComputing)
    | Binary operator left right =>
      match tight: operator.level < level with
        | True => byComputing
        | False =>
          let start :=
            startsClean left
              (if operator.level == 0 then 1 else operator.level)
              ([' ', ..operator.symbol.toList ++ [' ', ..(right.textAt (operator.level + 1)).toList]] ++ more)
          rewrite <- List.appendAssoc at start then start

theorem textLooser ∀ (formula: Formula) (level: Nat)
    (other: ∀ (operator: Operator) (left right: Formula) => formula = Binary operator left right
      → operator.level ≠ level):
    formula.textAt level = formula.textAt (level + 1) :=
  match formula with
    | Binary operator left right =>
      let apart := other operator left right byComputing
      match here: operator.level < level with
        | True => rewrite (arithmetic: operator.level < level + 1)
        | False => rewrite (arithmetic: (operator.level < level + 1: Bool) = False)
    | Number _ | Words _ | Ref _ | Negate _ | If _ _ _ | Summarise _ _ | Round _ _ => byComputing

theorem runsSymbol ∀ (text: Text) (blanks rest: List Char) (spaces: blanks.all Parse.isSpace)
    (ends: rest.takeWhile Parse.isSpace = []):
    Parse.Runs (() => symbol text) (text.toList ++ blanks) rest () :=
  Parse.runsBind
    (() => Parse.text text)
    (_ => Parse.spaces())
    text.toList
    blanks _
    rest
    ()
    ()
    byComputing
    (Parse.runsText text (blanks ++ rest))
    (Parse.runsSpaces blanks rest spaces ends)

--| A chain of operators of one level, and what of it is read already.
theorem chainReads ∀ (level room: Nat)
    (operand: () → {Parse Char} Formula) (join: () → {Parse Char} (Formula → Formula → Formula))
    (operands: ∀ (formula: Formula) => Fine formula → ReadsAt operand (level + 1) room formula)
    (joins: ∀ (operator: Operator) (rest: List Char) => operator.level = level
      → rest.takeWhile Parse.isSpace = []
      → Parse.Runs join (operator.symbol.toList ++ [' ']) rest (Binary operator))
    (follows: ∀ (operator: Operator) (rest: List Char) => operator.level = level
      → Ends (level + 1) (operator.symbol.toList ++ rest))
    (positive: 1 ≤ level) (formula: Formula)
    (fine: Fine formula)
    (blanks: List Char) (tail: List (List Char, (Formula → Formula → Formula, Formula))) (rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends (level + 1) (Parse.joinReads tail ++ rest))
    (runs: Parse.ManyRuns (() => Parse.chainStep operand join) tail rest)
    (fits: ((formula.textAt level).toList ++ blanks).length ≤ room):
    Parse.Runs
      (() => Parse.chainLeft operand join)
      (((formula.textAt level).toList ++ blanks) ++ Parse.joinReads tail)
      rest
      (Parse.chainFold formula (Parse.stepValues tail)) :=
  let plain: (∀ (operator: Operator) (left right: Formula) => formula = Binary operator left right
    → operator.level ≠ level)
    → Parse.Runs
      (() => Parse.chainLeft operand join)
      (((formula.textAt level).toList ++ blanks) ++ Parse.joinReads tail)
      rest
      (Parse.chainFold formula (Parse.stepValues tail)) :=
    other =>
      rewrite textLooser formula level other at fits then
        rewrite textLooser formula level other then
          Parse.runsChainLeft operand join _ formula tail rest (operands formula fine blanks _ spaces ends fits) runs
  match formula with
    | Binary operator left right =>
      if same: operator.level = level then
        let read := (operator.symbol.toList ++ [' ']) ++ ((right.textAt (level + 1)).toList ++ blanks)
        let step: (List Char, (Formula → Formula → Formula, Formula)) := (read, (Binary operator, right))
        let after := [' ', ..(right.textAt (level + 1)).toList ++ blanks ++ Parse.joinReads tail ++ rest]
        let joined: (read ++ Parse.joinReads tail) ++ rest = operator.symbol.toList ++ after :=
          rewrite repeatedly [List.appendAssoc]
        let clean: (((right.textAt (level + 1)).toList ++ blanks) ++ Parse.joinReads tail ++ rest).takeWhile
            Parse.isSpace
          = [] :=
          rewrite repeatedly [List.appendAssoc] then
            (startsClean right
              (level + 1)
              (blanks
                ++ Parse.joinReads tail
                ++ rest): ((right.textAt (level + 1)).toList ++ blanks ++ Parse.joinReads tail ++ rest).takeWhile
                Parse.isSpace
              = [])
        let text := textPlain operator left right level same positive
        let sizes := rewrite text at fits then rewrite repeatedly [List.lengthAppend] at fits then fits
        let runsStep: Parse.Runs (() => Parse.chainStep operand join) read (Parse.joinReads tail ++ rest) (
          Binary operator,
          right
        ) :=
          Parse.runsChainStep operand join
            (operator.symbol.toList ++ [' '])
            ((right.textAt (level + 1)).toList ++ blanks)
            (Parse.joinReads tail ++ rest)
            (Binary operator)
            right
            (joins operator _ same clean)
            (operands right fine.right blanks _ spaces ends (rewrite List.lengthAppend then arithmetic))
        let more :=
          chainReads level room operand join operands joins follows positive left fine.left
            [' ']
            [step, ..tail]
            rest
            byComputing
            (rewrite joined then follows operator after same)
            (empty => (match operator with | _ => cases), runsStep, runs)
            (rewrite List.lengthAppend then arithmetic)
        let sameText: ((((left.textAt level).toList
          ++ [' ', ..operator.symbol.toList ++ [' ', ..(right.textAt (level + 1)).toList]])
          ++ blanks)
          ++ Parse.joinReads tail)
          = ((left.textAt level).toList ++ [' ']) ++ (read ++ Parse.joinReads tail) :=
          rewrite repeatedly [List.appendAssoc]
        rewrite text, sameText then more
      plain (other left1 right1 equal => rewrite (cases: other = operator) then same)
    | Number _ | Words _ | Ref _ | Negate _ | If _ _ _ | Summarise _ _ | Round _ _ => plain (cases)

theorem runsOperator ∀ (choices: NonEmptyList Operator) (before: List Operator) (found: Operator)
    (later: List Operator) (rest: List Char)
    (absent: Parse.WordsAbsent (found.symbol.toList ++ [' ', ..rest]) (before.map (choice => (choice.symbol, choice))))
    (split: choices.toList = before ++ [found, ..later])
    (clean: rest.takeWhile Parse.isSpace = []):
    Parse.Runs (() => operator choices) (found.symbol.toList ++ [' ']) rest (Binary found) :=
  Parse.runsBind
    (() => Parse.pickBy choices .symbol)
    (found => (Parse.spaces(); Binary found))
    found.symbol.toList
    [' '] _
    rest
    found _
    byComputing
    (Parse.runsPickedByOf choices .symbol before found later [' ', ..rest] absent split)
    (Parse.runsBind Parse.spaces
      (_ => Binary found)
      [' ']
      [] _
      rest
      () _
      byComputing
      (Parse.runsSpaces [' '] rest byComputing clean)
      (Parse.runsPure (Binary found) rest))

theorem declinesOperator ∀ (choices: NonEmptyList Operator) (level: Nat) (rest: List Char)
    (ends: Ends level rest)
    (all: choices.toList.all (choice => Parse.startsWithBy (char => !canFollow level char) choice.symbol.toList)
      = True):
    Parse.Declines (() => operator choices) rest :=
  Parse.declinesBind
    (() => Parse.pickBy choices .symbol)
    (found => (Parse.spaces(); Binary found))
    rest
    (Parse.declinesPickedBy choices .symbol (char => !canFollow level char) rest all (char more equal =>
      let follows: canFollow level char = True := rewrite equal at ends then ends
      rewrite follows))

--| `self` reads what is shorter than `room`.
def Inner (self: () → {Parse Char} Formula) (room: Nat): Prop :=
  ∀ (formula: Formula) (blanks rest: List Char) => Fine formula
    → blanks.all Parse.isSpace = True
    → Ends 0 rest
    → ((formula.textAt 0).toList ++ blanks).length < room
    → Parse.Runs self ((formula.textAt 0).toList ++ blanks) rest formula

theorem operatorLoose ∀ (operator: Operator): operator.level < 3 := cases operator

theorem looseStarts ∀ (found: Operator) (rest: List Char)
    (loosest: found.level = 0):
    Ends 1 (found.symbol.toList ++ rest) :=
  match found with | Equals | Differs | Below | AtMost | Above | AtLeast => byComputing

theorem digitNotDash ∀ (char: Char) (digit: Parse.isDigit char = True): (char == '-') = False := match char with
  | '-' => (match digit with | ())
  | _ => arithmetic

theorem notStart ∀ [more: List Char] (first: Char)
    (apart: (first == '-') = False):
    Text.stripPrefixChars ['-'] [first, ..more] = None :=
  match found: Text.stripPrefixChars ['-'] [first, ..more] with
    | None => byComputing
    | Some rest =>
      let same := Text.stripPrefixCharsForward ['-'] [first, ..more] found
      let wrong := rewrite (cases: first = '-') at apart then apart
      match wrong with
        | ()

theorem noDash ∀ (input: List Char)
    (none: input.takeWhile (== '-') = []):
    Parse.Declines (() => Parse.text "-") input :=
  Parse.declinesText "-" input
    (match input with
      | [] => byComputing
      | [first, .._] =>
        match dash: first == '-' with
          | False => rewrite (notStart first dash))

--| What follows a name or number, past any spaces, doesn't go on with it.
theorem afterSpaces ∀ (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 3 rest):
    (blanks ++ rest).takeWhile .isAsciiDigit = [] :=
  match blanks with
    | [first, .._] =>
      (match first with
        | ' ' | '\t' => byComputing
        | _ => arithmetic)
    | [] =>
      match rest with
        | [] => byComputing
        | [first, .._] =>
          match first with
            | ')' | ',' | '=' | '<' | '>' | '+' | '-' | '*' | '/' => byComputing

theorem noDot ∀ (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 3 rest):
    Parse.Declines (() => Parse.char '.') (blanks ++ rest) :=
  match blanks with
    | [first, ..others] =>
      Parse.declinesChar '.' first
        (others ++ rest)
        (match first with
          | ' ' | '\t' => byComputing
          | _ => arithmetic)
    | [] =>
      match rest with
        | [] => Parse.declinesCharEnd '.'
        | [first, ..others] =>
          Parse.declinesChar '.' first others
            (match first with | ')' | ',' | '=' | '<' | '>' | '+' | '-' | '*' | '/' => byComputing)

theorem wholeReads ∀ (number: Decimal)
    (fine: number.places = 0) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 3 rest):
    Parse.Runs decimal ("${number}".toList ++ blanks) rest number :=
  let digits := number.digits.toText.toList
  let text: "${number}".toList = digits := rewrite fine
  let made: Decimal := { digits = (Text.fromList digits ++ "").toNat.getOrElse 0, places = 0 }
  let back: Text.fromList digits ++ "" = number.digits.toText := Text.toListInjective _ _ (rewrite List.appendNil)
  let value: (Text.fromList digits ++ "").toNat.getOrElse 0 = number.digits := rewrite back, Text.toNatToText
  let same: made = number := rewrite value then (Eq.cong (places => { number | places }) fine).flipped
  let runs: Parse.Runs decimal (digits ++ blanks) rest made :=
    Parse.runsBind
      (() => Parse.takeWhile1 "a number" Parse.isDigit) _
      digits
      blanks _
      rest
      (Text.fromList digits)
      made
      byComputing
      (Parse.runsTakeWhile1 _ _ digits _
        (Nat.toTextNotEmpty _)
        (Nat.toTextAllDigits _)
        (afterSpaces blanks rest spaces ends))
      (Parse.runsBind
        (() => Parse.optional (() => (Parse.char '.'; Parse.takeWhile1 "a digit" Parse.isDigit))) _
        []
        blanks _
        rest
        None
        made
        byComputing
        (Parse.declinesRuns _ _
          (Parse.declinesBind
            (() => Parse.char '.')
            (_ => Parse.takeWhile1 "a digit" Parse.isDigit) _
            (noDot blanks rest spaces ends)))
        (Parse.runsBind Parse.spaces _ blanks [] _ rest () made
          (rewrite List.appendNil)
          (Parse.runsSpaces blanks rest spaces (endsSpaces 3 rest ends))
          (Parse.runsPure made rest)))
  rewrite text then rewrite same at runs then runs

def chosen (self: () → {Parse Char} Formula) (name: Text): {Parse Char} Formula :=
  match [Sum, Min, Max].find (.name == name) with
    | Some summary => Summarise summary readRange()
    | None if name == "round" =>
      let inner := self()
      symbol ","
      Round inner self()
    | None =>
      let condition := self()
      symbol ","
      let yes := self()
      symbol ","
      If condition yes self()

--| The call of a function whose name is known: what is between its brackets
--| is read by `chosen`.
theorem namedReads ∀ (self: () → {Parse Char} Formula) (name read blanks rest: List Char) (formula: Formula)
    (lower: name.all .isAsciiLowercase = True)
    (some: name ≠ [])
    (known: (Text.fromList name == "if"
      || Text.fromList name == "round"
      || ([Sum, Min, Max].find (.name == Text.fromList name)).isSome)
      = True)
    (starts: (read ++ (([')'] ++ blanks) ++ rest)).takeWhile Parse.isSpace = [])
    (spaces: blanks.all Parse.isSpace = True)
    (clean: rest.takeWhile Parse.isSpace = [])
    (runs: Parse.Runs (() => chosen self (Text.fromList name)) read (([')'] ++ blanks) ++ rest) formula):
    Parse.Runs (() => call self) (name ++ ['('] ++ read ++ [')'] ++ blanks) rest formula :=
  runsMark _ _ rest formula (start =>
    Parse.runsBind
      (() => Parse.takeWhile1 "a function" .isAsciiLowercase) _
      name
      (['('] ++ read ++ [')'] ++ blanks) _
      rest
      (Text.fromList name)
      formula
      byComputing
      (Parse.runsTakeWhile1 "a function" .isAsciiLowercase name _ some lower byComputing)
      (Parse.runsBind Parse.spaces _ []
        (['('] ++ read ++ [')'] ++ blanks) _
        rest
        ()
        formula
        byComputing
        (Parse.runsSpaces [] _ byComputing byComputing)
        (Parse.runsBind
          (() =>
            Parse.ensureAt start
              (Text.fromList name == "if"
                || Text.fromList name == "round"
                || ([Sum, Min, Max].find (.name == Text.fromList name)).isSome)
              "there is no function called '${Text.fromList name}'") _
          []
          (['('] ++ read ++ [')'] ++ blanks) _
          rest
          ()
          formula
          byComputing
          (runsEnsure start _ _ _ known)
          (Parse.runsBind
            (() => symbol "(") _
            ['(']
            (read ++ [')'] ++ blanks) _
            rest
            ()
            formula
            byComputing
            (runsSymbol "(" [] _ byComputing (rewrite List.appendAssoc then starts))
            (Parse.runsBind
              (() => chosen self (Text.fromList name))
              (formula => (symbol ")"; formula))
              read
              ([')'] ++ blanks) _
              rest
              formula
              formula
              byComputing
              runs
              (Parse.runsBind
                (() => symbol ")")
                (_ => formula)
                ([')'] ++ blanks)
                [] _
                rest
                ()
                formula
                (rewrite List.appendNil)
                (runsSymbol ")" blanks rest spaces clean)
                (Parse.runsPure formula rest)))))))

theorem ifSizes ∀ (first second third blanks: List Char) (room: Nat)
    (fits: ((['i', 'f', '('] ++ (first ++ [',', ' '] ++ second ++ [',', ' '] ++ third) ++ [')']) ++ blanks).length
      ≤ room):
    first.length < room ∧ second.length < room ∧ third.length < room :=
  rewrite repeatedly [List.lengthAppend] at fits then (arithmetic, arithmetic, arithmetic)

theorem roundSizes ∀ (first second blanks: List Char) (room: Nat)
    (fits: ((['r', 'o', 'u', 'n', 'd', '('] ++ (first ++ [',', ' '] ++ second) ++ [')']) ++ blanks).length ≤ room):
    first.length < room ∧ second.length < room :=
  rewrite repeatedly [List.lengthAppend] at fits then (arithmetic, arithmetic)

--| The same reading, with what is read written another way.
theorem readAs ∀ [parser: () → {Parse Char} Formula] [read other rest: List Char] [formula: Formula]
    (runs: Parse.Runs parser read rest formula)
    (same: read = other):
    Parse.Runs parser other rest formula :=
  rewrite same.flipped then runs

theorem callReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula)
    (isCall: match formula with
      | If _ _ _ | Summarise _ _ | Round _ _ => True
      | _ => False):
    ReadsAt (() => call self) 3 room formula :=
  blanks rest spaces ends fits =>
    let clean := endsSpaces 3 rest ends
    let reads: ∀ (part: Formula) (next: List Char) => Fine part
      → Ends 0 next
      → (part.textAt 0).toList.length < room
      → Parse.Runs self (part.textAt 0).toList next part :=
      part next fine ends short =>
        let whole := inner part [] next fine byComputing ends (rewrite List.appendNil then short)
        rewrite List.appendNil (part.textAt 0).toList at whole then whole
    match formula with
      | If condition yes no =>
        let first := (condition.textAt 0).toList
        let second := (yes.textAt 0).toList
        let third := (no.textAt 0).toList
        let read := first ++ [',', ' '] ++ second ++ [',', ' '] ++ third
        let after := ([')'] ++ blanks) ++ rest
        let text: ((If condition yes no).textAt 3).toList = ['i', 'f', '('] ++ read ++ [')'] :=
          (rewrite repeatedly [List.appendAssoc])
        let sizes := ifSizes first second third blanks room (rewrite text at fits then fits)
        let runs: Parse.Runs (() => chosen self (Text.fromList ['i', 'f'])) read after (If condition yes no) :=
          Parse.runsBind self _ first
            ([',', ' '] ++ second ++ [',', ' '] ++ third) _
            after
            condition _
            byComputing
            (reads condition _ fine.left byComputing sizes.left)
            (Parse.runsBind
              (() => symbol ",") _
              [',', ' ']
              (second ++ [',', ' '] ++ third) _
              after
              () _
              byComputing
              (runsSymbol "," [' '] _ byComputing (rewrite List.appendAssoc then startsClean yes 0 _))
              (Parse.runsBind self _ second
                ([',', ' '] ++ third) _
                after
                yes _
                byComputing
                (reads yes _ fine.right.left byComputing sizes.right.left)
                (Parse.runsBind
                  (() => symbol ",") _
                  [',', ' ']
                  third _
                  after
                  () _
                  byComputing
                  (runsSymbol "," [' '] _ byComputing (startsClean no 0 after))
                  (Parse.runsMap self
                    (no => If condition yes no)
                    third
                    after
                    no
                    (reads no after fine.right.right byComputing sizes.right.right)))))
        let starts: (read ++ after).takeWhile Parse.isSpace = [] :=
          rewrite List.appendAssoc then startsClean condition 0 _
        let whole :=
          namedReads self
            ['i', 'f']
            read
            blanks
            rest
            (If condition yes no)
            byComputing
            cases
            byComputing
            starts
            spaces
            clean
            runs
        rewrite text then readAs whole (rewrite repeatedly [List.appendAssoc])
      | Round value places =>
        let first := (value.textAt 0).toList
        let second := (places.textAt 0).toList
        let read := first ++ [',', ' '] ++ second
        let after := ([')'] ++ blanks) ++ rest
        let name := ['r', 'o', 'u', 'n', 'd']
        let text: ((Round value places).textAt 3).toList = name ++ ['('] ++ read ++ [')'] :=
          (rewrite repeatedly [List.appendAssoc])
        let sizes := roundSizes first second blanks room (rewrite text at fits then fits)
        let runs: Parse.Runs (() => chosen self (Text.fromList name)) read after (Round value places) :=
          Parse.runsBind self _ first
            ([',', ' '] ++ second) _
            after
            value _
            byComputing
            (reads value _ fine.left byComputing sizes.left)
            (Parse.runsBind
              (() => symbol ",") _
              [',', ' ']
              second _
              after
              () _
              byComputing
              (runsSymbol "," [' '] _ byComputing (startsClean places 0 after))
              (Parse.runsMap self
                (places => Round value places)
                second
                after
                places
                (reads places after fine.right byComputing sizes.right)))
        let starts: (read ++ after).takeWhile Parse.isSpace = [] := rewrite List.appendAssoc then startsClean value 0 _
        let whole :=
          namedReads self name read blanks rest
            (Round value places)
            byComputing
            cases
            byComputing
            starts
            spaces
            clean
            runs
        rewrite text then readAs whole (rewrite repeatedly [List.appendAssoc])
      | Summarise summary range =>
        let first := "${range.first}".toList
        let last := "${range.last}".toList
        let read := first ++ [':'] ++ last
        let after := ([')'] ++ blanks) ++ rest
        let runs: Parse.Runs readRange read after range := runsMark _ read after range (start =>
          Parse.runsBind cell _ first
            ([':'] ++ last) _
            after
            range.first
            range
            byComputing
            (let whole := cellReads range.first [] (([':'] ++ last) ++ after) byComputing byComputing byComputing;
             rewrite List.appendNil first at whole then whole)
            (Parse.runsBind
              (() => symbol ":") _
              [':']
              last _
              after
              ()
              range
              byComputing
              (runsSymbol ":" [] _ byComputing
                (let (letter, others, text, upper) := cellStarts range.last;
                 rewrite text, (capital letter upper).right.left))
              (Parse.runsBind cell _ last [] _ after range.last range
                (rewrite List.appendNil)
                (let whole := cellReads range.last [] after byComputing byComputing byComputing;
                 rewrite List.appendNil last at whole then whole)
                (Parse.runsBind
                  (() =>
                    Parse.ensureAt start
                      (range.first.row <= range.last.row && range.first.column <= range.last.column)
                      "a range goes from its top left to its bottom right") _
                  []
                  [] _
                  after
                  ()
                  range
                  byComputing
                  (runsEnsure start _ _ _ arithmetic)
                  (Parse.runsPure range after)))))
        let starts: (read ++ after).takeWhile Parse.isSpace = [] :=
          let (letter, others, text, upper) := cellStarts range.first
          rewrite (text: first = [letter, ..others]), (capital letter upper).right.left
        let named: ∀ (name: List Char) => name.all .isAsciiLowercase = True
          → name ≠ []
          → (Text.fromList name == "if"
            || Text.fromList name == "round"
            || ([Sum, Min, Max].find (.name == Text.fromList name)).isSome)
            = True
          → Parse.Runs (() => chosen self (Text.fromList name)) read after (Summarise summary range)
          → Parse.Runs (() => call self) (name ++ ['('] ++ read ++ [')'] ++ blanks) rest (Summarise summary range) :=
          name lower some known runs =>
            namedReads self name read blanks rest _ lower some known starts spaces clean runs
        let chosenReads := Parse.runsMap readRange (range => Summarise summary range) read after range runs
        match summary with
          | Sum =>
            readAs
              (named ['s', 'u', 'm'] byComputing cases byComputing chosenReads)
              (rewrite repeatedly [List.appendAssoc])
          | Min =>
            readAs
              (named ['m', 'i', 'n'] byComputing cases byComputing chosenReads)
              (rewrite repeatedly [List.appendAssoc])
          | Max =>
            readAs
              (named ['m', 'a', 'x'] byComputing cases byComputing chosenReads)
              (rewrite repeatedly [List.appendAssoc])

theorem declinesNumber ∀ (input: List Char)
    (none: input.takeWhile Parse.isDigit = []):
    Parse.Declines (() => Number decimal()) input :=
  Parse.declinesBind decimal
    (number => Number number)
    input
    (Parse.declinesBind _ _ input (Parse.declinesTakeWhile1 _ _ input none))

theorem declinesWords ∀ (first: Char) (others: List Char)
    (not: (first == '"') = False):
    Parse.Declines (() => Words words()) [first, ..others] :=
  Parse.declinesBind words (text => Words text) _ (Parse.declinesBind _ _ _ (Parse.declinesChar '"' first others not))

theorem declinesRef ∀ (input: List Char)
    (none: input.takeWhile .isAsciiUppercase = []):
    Parse.Declines (() => Ref cell()) input :=
  Parse.declinesBind cell
    (cell => Ref cell)
    input
    (Parse.declinesBind _ _ input (Parse.declinesTakeWhile1 _ _ input none))

theorem declinesCall ∀ (self: () → {Parse Char} Formula) (input: List Char)
    (none: input.takeWhile .isAsciiLowercase = []):
    Parse.Declines (() => call self) input :=
  declinesMark _ input (start => Parse.declinesBind _ _ input (Parse.declinesTakeWhile1 _ _ input none))

def bracketed (self: () → {Parse Char} Formula): {Parse Char} Formula :=
  symbol "("
  let inner := self()
  symbol ")"
  inner

theorem bracketedReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (clean: rest.takeWhile Parse.isSpace = [])
    (fits: (['(', ..(formula.textAt 0).toList ++ [')']] ++ blanks).length ≤ room):
    Parse.Runs (() => bracketed self) (['(', ..(formula.textAt 0).toList ++ [')']] ++ blanks) rest formula :=
  let sizes := rewrite repeatedly [List.lengthAppend] at fits then fits
  let text := (formula.textAt 0).toList
  Parse.runsBind
    (() => symbol "(")
    (_ => (let inner := self(); symbol ")"; inner))
    ['(']
    ((text ++ [')']) ++ blanks) _
    rest
    ()
    formula
    byComputing
    (runsSymbol "(" [] _ byComputing
      (rewrite List.appendAssoc, List.appendAssoc then startsClean formula 0 (([')'] ++ blanks) ++ rest)))
    (Parse.runsBind self
      (inner => (symbol ")"; inner))
      text
      ([')'] ++ blanks) _
      rest
      formula
      formula
      (rewrite List.appendAssoc)
      (let whole := inner formula []
         (([')'] ++ blanks) ++ rest)
         fine
         byComputing
         byComputing
         (rewrite List.appendNil then arithmetic);
       rewrite List.appendNil at whole then whole)
      (Parse.runsBind
        (() => symbol ")")
        (_ => formula)
        ([')'] ++ blanks)
        [] _
        rest
        ()
        formula
        (rewrite List.appendNil)
        (runsSymbol ")" blanks rest spaces clean)
        (Parse.runsPure formula rest)))

theorem decimalReads ∀ (number: Decimal) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 3 rest):
    Parse.Runs decimal ("${number}".toList ++ blanks) rest number :=
  if fine: number.places = 0 then wholeReads number fine blanks rest spaces ends
  else pointReads number fine blanks rest spaces (afterSpaces blanks rest spaces ends) (endsSpaces 3 rest ends)

theorem oneQuote ∀ (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 3 rest):
    Parse.Declines (() => Parse.text "\"\"") ['"', ..blanks ++ rest] :=
  Parse.declinesText "\"\"" _
    (match blanks with
      | [first, .._] =>
        (match first with
          | ' ' | '\t' => byComputing
          | _ => arithmetic)
      | [] =>
        match rest with
          | [] => byComputing
          | [first, .._] =>
            match first with
              | ')' | ',' | '=' | '<' | '>' | '+' | '-' | '*' | '/' => byComputing)

theorem atomReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula)
    (atomic: match formula with
      | Negate _ => False
      | _ => True):
    ReadsAt (() => atom self) 3 room formula :=
  blanks rest spaces ends fits =>
    let clean := endsSpaces 3 rest ends
    let number: () → {Parse Char} Formula := () => Number decimal()
    let quote: () → {Parse Char} Formula := () => Words words()
    let ref: () → {Parse Char} Formula := () => Ref cell()
    let named: () → {Parse Char} Formula := () => call self
    let group: () → {Parse Char} Formula := () => bracketed self
    let asCall: ∀ (first: Char) (others: List Char) => Parse.Runs named [first, ..others] rest formula
      → ([first, ..others] ++ rest).takeWhile Parse.isDigit = []
      → (first == '"') = False
      → ([first, ..others] ++ rest).takeWhile .isAsciiUppercase = []
      → Parse.Runs (() => atom self) [first, ..others] rest formula :=
      first others run notDigit notQuote notUpper =>
        Parse.runsOneOfNext number quote
          [ref, named, group] _
          rest _
          (declinesNumber _ notDigit)
          (Parse.runsOneOfNext quote ref
            [named, group] _
            rest _
            (declinesWords first _ notQuote)
            (Parse.runsOneOfNext ref named
              [group] _
              rest _
              (declinesRef _ notUpper)
              (Parse.runsOneOfFirst named [group] _ rest _ run)))
    match formula with
      | Number value =>
        Parse.runsOneOfFirst number
          [quote, ref, named, group] _
          rest _
          (Parse.runsMap decimal (number => Number number) _ rest value (decimalReads value blanks rest spaces ends))
      | Words text =>
        let read: Parse.Runs quote ((quoted text).toList ++ blanks) rest (Words text) :=
          Parse.runsMap words
            (text => Words text) _
            rest
            text
            (wordsReads text blanks rest spaces clean (oneQuote blanks rest spaces ends))
        Parse.runsOneOfNext number quote
          [ref, named, group] _
          rest _
          (declinesNumber _ byComputing)
          (Parse.runsOneOfFirst quote [ref, named, group] _ rest _ read)
      | Ref wanted =>
        let (first, others, starts, letter) := cellStarts wanted
        let (notDigit, _, notQuote, _) := capital first letter
        let read: Parse.Runs ref ("${wanted}".toList ++ blanks) rest (Ref wanted) :=
          Parse.runsMap cell
            (wanted => Ref wanted) _
            rest
            wanted
            (cellReads wanted blanks rest spaces (afterSpaces blanks rest spaces ends) clean)
        rewrite (starts: ((Ref wanted).textAt 3).toList = [first, ..others]) then
          rewrite starts at read then
            Parse.runsOneOfNext number quote
              [ref, named, group] _
              rest _
              (declinesNumber _ (rewrite notDigit))
              (Parse.runsOneOfNext quote ref
                [named, group] _
                rest _
                (declinesWords first _ notQuote)
                (Parse.runsOneOfFirst ref [named, group] _ rest _ read))
      | If _ _ _ =>
        asCall 'i' _
          (callReads self room inner formula fine byComputing blanks rest spaces ends fits)
          byComputing
          byComputing
          byComputing
      | Round _ _ =>
        asCall 'r' _
          (callReads self room inner formula fine byComputing blanks rest spaces ends fits)
          byComputing
          byComputing
          byComputing
      | Summarise summary _ =>
        let run := callReads self room inner formula fine byComputing blanks rest spaces ends fits
        (match summary with
          | Sum => asCall 's' _ run byComputing byComputing byComputing
          | Min | Max => asCall 'm' _ run byComputing byComputing byComputing)
      | Binary operator left right =>
        let brackets := textBrackets operator left right 3 (operatorLoose operator)
        rewrite brackets at fits then
          rewrite brackets then
            Parse.runsOneOfNext number quote
              [ref, named, group] _
              rest _
              (declinesNumber _ byComputing)
              (Parse.runsOneOfNext quote ref
                [named, group] _
                rest _
                (declinesWords '(' _ byComputing)
                (Parse.runsOneOfNext ref named
                  [group] _
                  rest _
                  (declinesRef _ byComputing)
                  (Parse.runsOneOfNext named group [] _ rest _
                    (declinesCall self _ byComputing)
                    (Parse.runsOneOfFirst group [] _ rest _
                      (bracketedReads self room inner formula fine blanks rest spaces clean fits)))))

theorem signedReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula):
    ReadsAt (() => signed self) 3 room formula :=
  blanks rest spaces ends fits =>
    let body: (() → {Parse Char} Formula) → {Parse Char} Formula := again =>
      Parse.oneOf [() => (symbol "-"; Negate again()), () => atom self]
    let good: List Char → List Char → Formula → Prop := read rest formula =>
      Fine formula
        ∧ Ends 3 rest
        ∧ read.length ≤ room
        ∧ (∃ (blanks: List Char) => blanks.all Parse.isSpace = True ∧ read = (formula.textAt 3).toList ++ blanks)
    Parse.runsRecursive body good
      (again read rest formula holds nested =>
        let (fine, ends, fits, blanks, spaces, text) := holds
        let minus: () → {Parse Char} Formula := () => (symbol "-"; Negate again())
        let plain: () → {Parse Char} Formula := () => atom self
        let other: ((read ++ rest).takeWhile (== '-') = [])
          → (match formula with
            | Negate _ => False
            | _ => True)
          → Parse.Runs (() => body again) read rest formula :=
          noMinus atomic =>
            Parse.runsOneOfNext minus plain [] read rest formula
              (Parse.declinesBind
                (() => symbol "-")
                (_ => Negate again()) _
                (Parse.declinesBind (() => Parse.text "-") (_ => Parse.spaces()) _ (noDash _ noMinus)))
              (Parse.runsOneOfFirst plain [] read rest formula
                (rewrite text at fits then
                  rewrite text then atomReads self room inner formula fine atomic blanks rest spaces ends fits))
        match formula with
          | Negate under =>
            let shorter: read = ['-'] ++ ((under.textAt 3).toList ++ blanks) := text
            Parse.runsOneOfFirst minus
              [plain]
              read
              rest _
              (Parse.runsBind
                (() => symbol "-")
                (_ => Negate again())
                ['-']
                ((under.textAt 3).toList ++ blanks)
                read
                rest
                () _
                shorter
                (runsSymbol "-" [] _ byComputing (rewrite List.appendAssoc then startsClean under 3 (blanks ++ rest)))
                (Parse.runsMap again
                  (under => Negate under) _
                  rest
                  under
                  (nested _ rest under
                    (fine, ends, (rewrite shorter at fits then arithmetic), blanks, spaces, byComputing)
                    (rewrite shorter then arithmetic))))
          | Number value =>
            let (first, others, starts, digit) := numberStarts value
            other
              (rewrite text, (starts: ((Number value).textAt 3).toList = [first, ..others]), digitNotDash first digit)
              byComputing
          | Ref wanted =>
            let (first, others, starts, letter) := cellStarts wanted
            other
              (rewrite text,
                  (starts: ((Ref wanted).textAt 3).toList = [first, ..others]),
                  (capital first letter).right.right.right)
              byComputing
          | Words _ | If _ _ _ | Round _ _ => other (rewrite text) byComputing
          | Summarise summary _ =>
            other (rewrite text then (match summary with | Sum | Min | Max => byComputing)) byComputing
          | Binary operator left right =>
            other (rewrite text, textBrackets operator left right 3 (operatorLoose operator)) byComputing) _
      rest
      formula
      (fine, ends, fits, blanks, spaces, byComputing)

theorem productReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula):
    ReadsAt (() => product self) 2 room formula :=
  blanks rest spaces ends fits =>
    let whole :=
      chainReads 2 room
        (() => signed self)
        (() => operator [Times, DividedBy])
        (signedReads self room inner)
        (found rest same clean =>
          match found with
            | Times => runsOperator [Times, DividedBy] [] Times [DividedBy] rest byComputing byComputing clean
            | DividedBy =>
              runsOperator [Times, DividedBy] [Times] DividedBy [] rest (byComputing, byComputing) byComputing clean)
        (found rest same => match found with | Times | DividedBy => byComputing)
        byComputing
        formula
        fine
        blanks
        []
        rest
        spaces
        (endsLooser 2 rest ends)
        (Parse.declinesChainStep
          (() => signed self)
          (() => operator [Times, DividedBy])
          rest
          (declinesOperator [Times, DividedBy] 2 rest ends byComputing))
        fits
    rewrite List.appendNil ((formula.textAt 2).toList ++ blanks) at whole then whole

theorem sumReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula):
    ReadsAt (() => sum self) 1 room formula :=
  blanks rest spaces ends fits =>
    let whole :=
      chainReads 1 room
        (() => product self)
        (() => operator [Plus, Minus])
        (productReads self room inner)
        (found rest same clean =>
          match found with
            | Plus => runsOperator [Plus, Minus] [] Plus [Minus] rest byComputing byComputing clean
            | Minus => runsOperator [Plus, Minus] [Plus] Minus [] rest (byComputing, byComputing) byComputing clean)
        (found rest same => match found with | Plus | Minus => byComputing)
        byComputing
        formula
        fine
        blanks
        []
        rest
        spaces
        (endsLooser 1 rest ends)
        (Parse.declinesChainStep
          (() => product self)
          (() => operator [Plus, Minus])
          rest
          (declinesOperator [Plus, Minus] 1 rest ends byComputing))
        fits
    rewrite List.appendNil ((formula.textAt 1).toList ++ blanks) at whole then whole

theorem textComparison ∀ (operator: Operator) (left right: Formula)
    (loosest: operator.level = 0):
    ((Binary operator left right).textAt 0).toList
      = (left.textAt 1).toList ++ [' ', ..operator.symbol.toList ++ [' ', ..(right.textAt 1).toList]] :=
  match operator with | Equals | Differs | Below | AtMost | Above | AtLeast => byComputing

theorem runsJoin ∀ (found: Operator) (rest: List Char)
    (loosest: found.level = 0)
    (clean: rest.takeWhile Parse.isSpace = []):
    Parse.Runs
      (() => operator [AtMost, Differs, AtLeast, Below, Above, Equals])
      (found.symbol.toList ++ [' '])
      rest
      (Binary found) :=
  let choices: NonEmptyList Operator := [AtMost, Differs, AtLeast, Below, Above, Equals]
  match found with
    | AtMost =>
      runsOperator choices [] AtMost [Differs, AtLeast, Below, Above, Equals] rest byComputing byComputing clean
    | Differs =>
      runsOperator choices
        [AtMost]
        Differs
        [AtLeast, Below, Above, Equals]
        rest
        (byComputing, byComputing)
        byComputing
        clean
    | AtLeast =>
      runsOperator choices
        [AtMost, Differs]
        AtLeast
        [Below, Above, Equals]
        rest
        (byComputing, byComputing, byComputing)
        byComputing
        clean
    | Below =>
      runsOperator choices
        [AtMost, Differs, AtLeast]
        Below
        [Above, Equals]
        rest
        (byComputing, byComputing, byComputing, byComputing)
        byComputing
        clean
    | Above =>
      runsOperator choices
        [AtMost, Differs, AtLeast, Below]
        Above
        [Equals]
        rest
        (byComputing, byComputing, byComputing, byComputing, byComputing)
        byComputing
        clean
    | Equals =>
      runsOperator choices
        [AtMost, Differs, AtLeast, Below, Above]
        Equals
        []
        rest
        (byComputing, byComputing, byComputing, byComputing, byComputing, byComputing)
        byComputing
        clean

theorem comparisonReads ∀ (self: () → {Parse Char} Formula) (room: Nat)
    (inner: Inner self room) (formula: Formula)
    (fine: Fine formula):
    ReadsAt (() => comparison self) 0 room formula :=
  blanks rest spaces ends fits =>
    let plain: (∀ (operator: Operator) (left right: Formula) => formula = Binary operator left right
      → operator.level ≠ 0)
      → Parse.Runs (() => comparison self) ((formula.textAt 0).toList ++ blanks) rest formula :=
      other =>
        rewrite textLooser formula 0 other at fits then
          rewrite textLooser formula 0 other then
            Parse.runsBind
              (() => sum self) _
              ((formula.textAt 1).toList ++ blanks)
              [] _
              rest
              formula
              formula
              (rewrite List.appendNil)
              (sumReads self room inner formula fine blanks rest spaces (endsLooser 0 rest ends) fits)
              (Parse.runsBind
                (() => Parse.optional (() => operator [AtMost, Differs, AtLeast, Below, Above, Equals])) _
                []
                []
                []
                rest
                None
                formula
                byComputing
                (Parse.declinesRuns _ rest
                  (declinesOperator [AtMost, Differs, AtLeast, Below, Above, Equals] 0 rest ends byComputing))
                (Parse.runsPure formula rest))
    match formula with
      | Binary found left right =>
        if loosest: found.level = 0 then
          let text := textComparison found left right loosest
          let sizes := rewrite text at fits then rewrite repeatedly [List.lengthAppend] at fits then fits
          let second := (right.textAt 1).toList ++ blanks
          let after := found.symbol.toList ++ [' ', ..second]
          let split: (((left.textAt 1).toList ++ [' ', ..found.symbol.toList ++ [' ', ..(right.textAt 1).toList]])
            ++ blanks)
            = ((left.textAt 1).toList ++ [' ']) ++ after :=
            rewrite repeatedly [List.appendAssoc]
          let rejoined: after = (found.symbol.toList ++ [' ']) ++ second := rewrite repeatedly [List.appendAssoc]
          let clean: (second ++ rest).takeWhile Parse.isSpace = [] :=
            rewrite List.appendAssoc then startsClean right 1 (blanks ++ rest)
          let opens: Ends 1 (after ++ rest) :=
            rewrite List.appendAssoc then looseStarts found ([' ', ..second] ++ rest) loosest
          rewrite text, split then
            Parse.runsBind
              (() => sum self) _
              ((left.textAt 1).toList ++ [' '])
              after _
              rest
              left
              (Binary found left right)
              byComputing
              (sumReads self room inner left fine.left
                [' ']
                (after ++ rest)
                byComputing
                opens
                (rewrite List.lengthAppend then arithmetic))
              (Parse.runsBind
                (() => Parse.optional (() => operator [AtMost, Differs, AtLeast, Below, Above, Equals])) _
                (found.symbol.toList ++ [' '])
                second
                after
                rest
                (Some (Binary found))
                (Binary found left right)
                rejoined
                (Parse.runsOptional _ _ _ _ (runsJoin found (second ++ rest) loosest clean))
                (Parse.runsMap
                  (() => sum self)
                  (right => Binary found left right)
                  second
                  rest
                  right
                  (sumReads self room inner right fine.right blanks rest spaces
                    (endsLooser 0 rest ends)
                    (rewrite List.lengthAppend then arithmetic))))
        plain (other left1 right1 equal => rewrite (cases: other = found) then loosest)
      | Number _ | Words _ | Ref _ | Negate _ | If _ _ _ | Summarise _ _ | Round _ _ => plain (cases)

theorem formulaReads ∀ (formula: Formula)
    (fine: Fine formula) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (ends: Ends 0 rest):
    Parse.Runs readFormula ((formula.textAt 0).toList ++ blanks) rest formula :=
  let good: List Char → List Char → Formula → Prop := read rest formula =>
    Fine formula
      ∧ Ends 0 rest
      ∧ (∃ (blanks: List Char) => blanks.all Parse.isSpace = True ∧ read = (formula.textAt 0).toList ++ blanks)
  Parse.runsRecursive comparison good
    (self read rest formula holds nested =>
      let (fine, ends, blanks, spaces, text) := holds
      let inner: Inner self read.length := other blanks rest fine spaces ends short =>
        nested _ rest other (fine, ends, blanks, spaces, byComputing) short
      rewrite text at inner then
        rewrite text then comparisonReads self _ inner formula fine blanks rest spaces ends arithmetic) _
    rest
    formula
    (fine, ends, blanks, spaces, byComputing)

--| A formula reads back as it was from how it is printed.
theorem readsBack ∀ (formula: Formula)
    (fine: Fine formula):
    Fail.toResult (() => Parse.line "${formula}" readFormula) = Ok formula :=
  let whole := formulaReads formula fine [] [] byComputing byComputing
  rewrite List.appendNil (formula.textAt 0).toList at whole then
    Parse.runsLine "${formula}" readFormula formula (Parse.runsWithFinalLineBreakNone _ _ _ whole)
