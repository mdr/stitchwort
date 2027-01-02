namespace Tiny.Proofs
import Std (Char, List, Nat, Parse, Text)
import Std.Parse (Located)
import Tiny (..)
import Tiny.Spec (..)

def andBlanks (value: Located Token): {Parse Char} Located Token :=
  blanks()
  value

--| One round of the lexer: a token and the blanks after it.
def lexOne (): {Parse Char} Located Token :=
  let found := Parse.located token
  blanks()
  found

--| A token's characters, the blanks after them, and the token, one after
--| another to the end of the source.
def Lexes: (steps: List (List Char, List Char, Token)) → (source: List Char) → Prop
  | [], source => source = []
  | [(word, space, found), ..more], source =>
    ∃ (rest: List Char) => source = word ++ space ++ rest
      ∧ word ≠ []
      ∧ Parse.Runs token word (space ++ rest) found
      ∧ Parse.Runs blanks space rest ()
      ∧ Lexes more rest

--| The tokens of some steps, the first read at `offset`.
def lexedAt (offset: Nat): (steps: List (List Char, List Char, Token)) → List (Located Token)
  | [] => []
  | [(word, space, found), ..more] =>
    [{ value = found, offset, length = word.length }, ..lexedAt (offset + (word ++ space).length) more]

theorem lexedValues ∀ (steps: List (List Char, List Char, Token)) (offset: Nat):
    (lexedAt offset steps).map .value = steps.map (step => step.snd.snd) :=
  match steps with
    | [] => byComputing
    | [(word, space, found), ..more] => rewrite lexedValues more (offset + (word ++ space).length)

theorem stepsShort ∀ (steps: List (List Char, List Char, Token)) (source: List Char)
    (lexes: Lexes steps source):
    steps.length ≤ source.length :=
  match steps with
    | [] => arithmetic
    | [(word, space, found), ..more] =>
      let (rest, whole, some, _, _, later) := lexes
      match word with
        | [] => cases
        | [_, ..others] =>
          rewrite whole then
            arithmetic [
              stepsShort more rest later,
              List.lengthAppend others (space ++ rest),
              List.lengthAppend space rest
            ]

theorem lexOneRuns ∀ (state: Parse.State Char) (word space rest: List Char) (found: Token)
    (reads: Parse.Runs token word (space ++ rest) found)
    (skips: Parse.Runs blanks space rest ()):
    Parse.RunsFrom state lexOne (word ++ space) rest {
      value = found,
      offset = state.at.offset,
      length = word.length
    } :=
  Parse.runsFromBindAt state
    (() => Parse.located token)
    andBlanks
    word
    space _ _ _ _
    byComputing
    (Parse.runsFromLocated state token word (space ++ rest) found reads)
    (middle restIs leftIs offsetIs =>
      Parse.runsOnMap (_ => { value = found, offset = state.at.offset, length = word.length }) skips middle)

theorem tokenEnds: Parse.Declines token [] :=
  Parse.declinesOneOf [() => Num Parse.nat(), word, () => Key (Parse.pickBy symbols (symbol => symbol))] [] (
    Parse.declinesBind Parse.nat Num [] (Parse.declinesNat [] byComputing),
    Parse.declinesBind
      (() => Parse.satisfy "a name" isNameStart)
      (first => let rest := Parse.takeWhile isNamePart; wordToken (Text.fromList [first, ..rest.toList]))
      []
      (Parse.declinesSatisfyEnd "a name" isNameStart),
    Parse.declinesBind
      (() => Parse.pickBy symbols (symbol => symbol))
      Key
      []
      (Parse.declinesPickedByOf symbols (symbol => symbol) [] cases),
    byComputing
  )

theorem lexOneEnds: Parse.Declines lexOne [] :=
  Parse.declinesBind
    (() => Parse.located token)
    andBlanks
    []
    (Parse.declinesMark
      (before =>
        let value := token()
        let after := Parse.mark()
        { value, offset = before.offset, length = after.offset - before.offset })
      []
      (before is => Parse.declinesBind token _ [] tokenEnds))

theorem roundsRun ∀ (steps: List (List Char, List Char, Token)) (source: List Char) (fuel: Nat)
    (found: List (Located Token)) (state: Parse.State Char)
    (enough: steps.length < fuel)
    (lexes: Lexes steps source):
    Parse.RunsFrom state
      (() => Parse.manyFrom fuel lexOne found state.at)
      source
      []
      (found.reverse ++ lexedAt state.at.offset steps) :=
  match steps with
    | [] =>
      let none: source = [] := lexes
      rewrite none then Parse.runsManyFrom lexOne [] [] fuel found enough lexOneEnds state
    | [(word, space, one), ..more] =>
      match fuel with
        | Succ less =>
          let (rest, whole, some, reads, skips, later) := lexes
          let first: Located Token := { value = one, offset = state.at.offset, length = word.length }
          Parse.runsFromBindAt state
            (() => Parse.optional lexOne)
            (Parse.manyRound less lexOne found state.at)
            (word ++ space)
            rest
            source
            []
            (Some first) _
            (rewrite whole, List.appendAssoc word space rest)
            (Parse.runsFromOptionalOf state lexOne
              (word ++ space) _
              first
              (lexOneRuns state word space _ one
                (rewrite List.appendNil rest then reads)
                (rewrite List.appendNil rest then skips)))
            (middle restIs leftIs offsetIs =>
              Parse.runsFromManyRound state.at less lexOne found first middle rest [] _
                (match word with
                  | [] => cases
                  | [_, ..others] => rewrite offsetIs then arithmetic)
                (rewrite <- offsetIs,
                    <- List.appendAssoc found.reverse [first] (lexedAt middle.at.offset more),
                    <- List.reverseCons first found then
                  roundsRun more rest less [first, ..found] middle arithmetic later))

theorem lexerRuns ∀ (steps: List (List Char, List Char, Token)) (source: List Char) (state: Parse.State Char)
    (lexes: Lexes steps source):
    Parse.RunsFrom state (() => Parse.many lexOne) source [] (lexedAt state.at.offset steps) :=
  restIs leftIs =>
    roundsRun steps source
      (Succ state.at.left)
      []
      state
      (rewrite leftIs, restIs, List.appendNil source then arithmetic [stepsShort steps source lexes])
      lexes
      restIs
      leftIs

theorem scanRuns ∀ (state: Parse.State Char) (source: List Char) (steps: List (List Char, List Char, Token))
    (starts: Parse.Runs blanks [] source ())
    (lexes: Lexes steps source):
    Parse.RunsFrom state scan source [] (lexedAt state.at.offset steps) :=
  Parse.runsFromBind state blanks
    (_ => Parse.many lexOne)
    []
    source
    source
    []
    () _
    byComputing
    (rewrite List.appendNil source then starts)
    (middle restIs leftIs offsetIs =>
      rewrite <- (offsetIs: middle.at.offset = state.at.offset) then lexerRuns steps source middle lexes)

--| What is left doesn't start with a blank or a comment.
def Clear (rest: List Char): Prop := match rest with
  | [] => True
  | [c, .._] => isBlank c = False ∧ (c == '#') = False

--| What is left is nothing or starts with a blank.
def Spaced (rest: List Char): Prop := match rest with
  | [] => True
  | [c, .._] => c = ' '

theorem letterNotDigit ∀ (c: Char) (h: isNameStart c = True): Parse.isDigit c = False := byFacts

theorem noBlank ∀ (rest: List Char) (clear: Clear rest): Parse.Declines (() => Parse.oneOf [space, comment]) rest :=
  match rest with
    | [] => Parse.declinesOneOf [space, comment] [] (
      Parse.declinesBind
        (() => Parse.takeWhile1 "a space" isBlank)
        (_ => ())
        []
        (Parse.declinesTakeWhile1 "a space" isBlank [] byComputing),
      Parse.declinesBind
        (() => Parse.char '#')
        (_ => let _ := Parse.takeWhile (c => c != '\n'); ())
        []
        (Parse.declinesCharEnd '#'),
      byComputing
    )
    | [c, ..more] =>
      let (blank, hash) := clear
      Parse.declinesOneOf [space, comment] [c, ..more] (
        Parse.declinesBind
          (() => Parse.takeWhile1 "a space" isBlank)
          (_ => ())
          [c, ..more]
          (Parse.declinesTakeWhile1 "a space" isBlank [c, ..more] (rewrite blank)),
        Parse.declinesBind
          (() => Parse.char '#')
          (_ => let _ := Parse.takeWhile (c => c != '\n'); ())
          [c, ..more]
          (Parse.declinesChar '#' c more hash),
        byComputing
      )

theorem blanksEnd ∀ (rest: List Char) (clear: Clear rest): Parse.Runs blanks [] rest () :=
  Parse.runsOnMap (_ => ()) (Parse.runsMany (() => Parse.oneOf [space, comment]) [] rest (noBlank rest clear))

theorem blanksOne ∀ (rest: List Char) (clear: Clear rest): Parse.Runs blanks [' '] rest () :=
  let stops: rest.takeWhile isBlank = [] := match rest with
    | [] => byComputing
    | [c, ..more] => rewrite (clear: isBlank c = False ∧ (c == '#') = False).left
  let one: Parse.Runs (() => Parse.oneOf [space, comment]) [' '] rest () :=
    Parse.runsOneOfFirst space
      [comment]
      [' ']
      rest
      ()
      (Parse.runsOnMap (_ => ()) (Parse.runsTakeWhile1 "a space" isBlank [' '] rest cases byComputing stops))
  Parse.runsOnMap
    (_ => ())
    (Parse.runsMany (() => Parse.oneOf [space, comment]) [([' '], ())] rest (cases, one, noBlank rest clear))

theorem notNumber ∀ (c: Char) (more: List Char)
    (digit: Parse.isDigit c = False):
    Parse.Declines (() => Num Parse.nat()) [c, ..more] :=
  Parse.declinesBind Parse.nat Num [c, ..more] (Parse.declinesNat [c, ..more] (rewrite digit))

theorem wordRuns ∀ (text: Text) (rest: List Char)
    (isOne: isWord text = True)
    (spaced: Spaced rest):
    Parse.Runs token text.toList rest (wordToken text) :=
  match chars: text.toList with
    | [c, ..cs] =>
      let both: (isNameStart c && cs.all isNamePart) = True := isOne
      let start: isNameStart c = True := cases
      let parts: cs.all isNamePart = True := cases
      let stops: rest.takeWhile isNamePart = [] := match rest with
        | [] => byComputing
        | [d, ..more] => rewrite (spaced: d = ' ')
      let whole: wordToken (Text.fromList [c, ..(Text.fromList cs).toList]) = wordToken text :=
        rewrite Text.toFromList cs, <- chars, Text.fromToList text
      let run: Parse.Runs word [c, ..cs] rest (wordToken text) :=
        rewrite <- whole then
          Parse.runsOnThen
            (Parse.runsSatisfy "a name" isNameStart c (cs ++ rest) start)
            (Parse.runsOnMap
              (rest => wordToken (Text.fromList [c, ..rest.toList]))
              (Parse.runsTakeWhile isNamePart cs rest parts stops))
      Parse.runsOneOfNext
        (() => Num Parse.nat())
        word
        [() => Key (Parse.pickBy symbols (symbol => symbol))]
        [c, ..cs]
        rest
        (wordToken text)
        (notNumber c (cs ++ rest) (letterNotDigit c start))
        (Parse.runsOneOfFirst word
          [() => Key (Parse.pickBy symbols (symbol => symbol))]
          [c, ..cs]
          rest
          (wordToken text)
          run)

theorem symbolRuns ∀ (text: Text) (before later: List Text) (c: Char) (cs rest: List Char)
    (chars: text.toList = [c, ..cs])
    (split: symbols.toList = before ++ [text, ..later])
    (absent: Parse.WordsAbsent (text.toList ++ rest) (before.map (v => (v, v))))
    (digit: Parse.isDigit c = False)
    (name: isNameStart c = False):
    Parse.Runs token text.toList rest (Key text) :=
  let run: Parse.Runs (() => Key (Parse.pickBy symbols (symbol => symbol))) text.toList rest (Key text) :=
    Parse.runsOnMap Key (Parse.runsPickedByOf symbols (symbol => symbol) before text later rest absent split)
  Parse.runsOneOfNext
    (() => Num Parse.nat())
    word
    [() => Key (Parse.pickBy symbols (symbol => symbol))]
    text.toList
    rest
    (Key text)
    (rewrite chars then notNumber c (cs ++ rest) digit)
    (Parse.runsOneOfNext word
      (() => Key (Parse.pickBy symbols (symbol => symbol)))
      []
      text.toList
      rest
      (Key text)
      (rewrite chars then
        Parse.declinesBind
          (() => Parse.satisfy "a name" isNameStart)
          (first => let rest := Parse.takeWhile isNamePart; wordToken (Text.fromList [first, ..rest.toList]))
          [c, ..cs ++ rest]
          (Parse.declinesSatisfy "a name" isNameStart c (cs ++ rest) name))
      (Parse.runsOneOfFirst (() => Key (Parse.pickBy symbols (symbol => symbol))) [] text.toList rest (Key text) run))

--| A token as an expression is written with.
def Plain: Token → Prop
  | Num _ => True
  | Name name => isName name = True
  | Key text =>
    match text with
      | "true" | "false" | "not" | "and" | "or" => True
      | "(" | ")" | "-" | "+" | "*" | "/" | "%" | "<" | "<=" | "==" => True
      | _ => False

theorem tokenRuns ∀ (one: Token) (rest: List Char)
    (plain: Plain one)
    (spaced: Spaced rest):
    Parse.Runs token one.text.toList rest one :=
  match one with
    | Num n =>
      let stops: rest.takeWhile Parse.isDigit = [] := match rest with
        | [] => byComputing
        | [d, ..more] => rewrite (spaced: d = ' ')
      Parse.runsOneOfFirst
        (() => Num Parse.nat())
        [word, () => Key (Parse.pickBy symbols (symbol => symbol))] _
        rest
        (Num n)
        (Parse.runsOnMap Num (Parse.runsNatText n rest stops))
    | Name name =>
      let isOne: isWord name = True := cases
      let free: reserved.contains name = False := cases
      let same: wordToken name = Name name := rewrite free
      rewrite <- same then wordRuns name rest isOne spaced
    | Key "true" => wordRuns "true" rest byComputing spaced
    | Key "false" => wordRuns "false" rest byComputing spaced
    | Key "not" => wordRuns "not" rest byComputing spaced
    | Key "and" => wordRuns "and" rest byComputing spaced
    | Key "or" => wordRuns "or" rest byComputing spaced
    | Key "<=" =>
      symbolRuns "<=" []
        ["==", "<", "=", "+", "-", "*", "/", "%", "(", ")", "{", "}"]
        '<'
        ['=']
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "==" =>
      symbolRuns "=="
        ["<="]
        ["<", "=", "+", "-", "*", "/", "%", "(", ")", "{", "}"]
        '='
        ['=']
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "<" =>
      symbolRuns "<"
        ["<=", "=="]
        ["=", "+", "-", "*", "/", "%", "(", ")", "{", "}"]
        '<'
        []
        rest
        byComputing
        byComputing
        (match rest with
          | [] => cases
          | [d, ..more] => rewrite (spaced: d = ' ') then cases)
        byComputing
        byComputing
    | Key "+" =>
      symbolRuns "+"
        ["<=", "==", "<", "="]
        ["-", "*", "/", "%", "(", ")", "{", "}"]
        '+'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "-" =>
      symbolRuns "-"
        ["<=", "==", "<", "=", "+"]
        ["*", "/", "%", "(", ")", "{", "}"]
        '-'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "*" =>
      symbolRuns "*"
        ["<=", "==", "<", "=", "+", "-"]
        ["/", "%", "(", ")", "{", "}"]
        '*'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "/" =>
      symbolRuns "/"
        ["<=", "==", "<", "=", "+", "-", "*"]
        ["%", "(", ")", "{", "}"]
        '/'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "%" =>
      symbolRuns "%"
        ["<=", "==", "<", "=", "+", "-", "*", "/"]
        ["(", ")", "{", "}"]
        '%'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key "(" =>
      symbolRuns "("
        ["<=", "==", "<", "=", "+", "-", "*", "/", "%"]
        [")", "{", "}"]
        '('
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing
    | Key ")" =>
      symbolRuns ")"
        ["<=", "==", "<", "=", "+", "-", "*", "/", "%", "("]
        ["{", "}"]
        ')'
        []
        rest
        byComputing
        byComputing
        cases
        byComputing
        byComputing

theorem digitClear ∀ (c: Char) (is: c.isAsciiDigit = True): isBlank c = False ∧ (c == '#') = False := match c with
  | ' ' | '\t' | '\r' | '\n' | '#' => cases
  | _ => cases

theorem letterClear ∀ (c: Char) (is: isNameStart c = True): isBlank c = False ∧ (c == '#') = False := match c with
  | ' ' | '\t' | '\r' | '\n' | '#' => cases
  | _ => cases

theorem tokenClear ∀ (one: Token) (rest: List Char)
    (plain: Plain one):
    one.text.toList ≠ [] ∧ Clear (one.text.toList ++ rest) :=
  match one with
    | Num n =>
      let digits: n.toText.toList.all Char.isAsciiDigit = True := Nat.toTextAllDigits n
      let some: n.toText.toList ≠ [] := Nat.toTextNotEmpty n
      match shape: n.toText.toList with
        | [] => cases
        | [c, ..more] => (cases, digitClear c cases)
    | Name name =>
      let isOne: isWord name = True := cases
      match shape: name.toList with
        | [c, ..more] => (cases, letterClear c cases)
    | Key "true" |
        Key "false" |
        Key "not" |
        Key "and" |
        Key "or" |
        Key "<=" |
        Key "==" |
        Key "<" |
        Key "+" |
        Key "-" |
        Key "*" |
        Key "/" |
        Key "%" |
        Key "(" |
        Key ")" => (cases, byComputing, byComputing)

--| The steps the lexer takes on some tokens' text with spaces between.
def spacedSteps: List Token → List (List Char, List Char, Token)
  | [] => []
  | [one] => [(one.text.toList, [], one)]
  | [one, ..more] => [(one.text.toList, [' '], one), ..spacedSteps more]

theorem stepsValues ∀ (tokens: List Token): (spacedSteps tokens).map (step => step.snd.snd) = tokens :=
  match tokens with
    | [] | [_] => byComputing
    | [one, two, ..more] => rewrite stepsValues [two, ..more]

theorem joinClear ∀ (one: Token) (more: List Token)
    (plain: Plain one):
    Clear (Text.joinWith [one.text, ..more.map .text] " ").toList :=
  match more with
    | [] => rewrite <- List.appendNil one.text.toList then (tokenClear one [] plain).right
    | [two, ..others] => (tokenClear one [' ', ..(Text.joinWith [two.text, ..others.map .text] " ").toList] plain).right

theorem textClear ∀ (tokens: List Token)
    (plain: List.All Plain tokens):
    Clear (tokens.map .text |> .joinWith " ").toList :=
  match tokens with
    | [] => byComputing
    | [one, ..more] => joinClear one more plain.left

theorem spacedLexes ∀ (tokens: List Token)
    (plain: List.All Plain tokens):
    Lexes (spacedSteps tokens) (tokens.map .text |> .joinWith " ").toList :=
  match tokens with
    | [] => byComputing
    | [one] =>
      let (first, _) := plain
      (
        [],
        (rewrite Text.joinWithSingle one.text " ", List.appendNil one.text.toList),
        (tokenClear one [] first).left,
        tokenRuns one [] first byComputing,
        blanksEnd [] byComputing,
        byComputing
      )
    | [one, two, ..more] =>
      let (first, second, others) := plain
      let rest := (Text.joinWith [two.text, ..more.map .text] " ").toList
      (
        rest,
        byComputing,
        (tokenClear one [] first).left,
        tokenRuns one [' ', ..rest] first byComputing,
        blanksOne rest (joinClear two more second),
        spacedLexes [two, ..more] (second, others)
      )
