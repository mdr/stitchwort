import Parse.Problem (Expected)

-- Completeness for tokens, beside Parse/Runs.sw.

--| `located p` where `p` reads `read` and gives `v`, from `state`: it reads
--| the same and gives `v` with `state`'s offset and `read`'s length. The
--| offset depends on where the parse is, so this is about one state
--| (`Parse.RunsFrom`), as the lemmas about `many` are.
theorem Parse.runsFromLocated ∀ (state: Parse.State Char) (p: () → {Parse Char} a) (read rest: List Char) (v: a)
    (runs: Parse.Runs p read rest v):
    Parse.RunsFrom state (() => Parse.located p) read rest {
      value = v,
      offset = state.at.offset,
      length = read.length
    } :=
  Parse.runsFromMark state
    (start =>
      let value := p()
      let finish := Parse.mark()
      { value, offset = start.offset, length = finish.offset - start.offset })
    read
    rest
    { value = v, offset = state.at.offset, length = read.length }
    (Parse.runsFromBind state p
      (value =>
        let finish := Parse.mark()
        { value, offset = state.at.offset, length = finish.offset - state.at.offset })
      read
      []
      read
      rest
      v
      { value = v, offset = state.at.offset, length = read.length }
      (List.appendNil read).flipped
      runs
      (middle atRest honest offset =>
        let sameLength: middle.at.offset - state.at.offset = read.length := arithmetic
        Parse.runsFromMark middle
          (finish =>
            ({ value = v, offset = state.at.offset, length = finish.offset - state.at.offset }: Parse.Located a))
          []
          rest
          { value = v, offset = state.at.offset, length = read.length }
          (rewrite sameLength then Parse.runsPure _ rest middle)))

--| `located p` declines where `p` does.
theorem Parse.declinesLocated ∀ (p: () → {Parse Char} a) (input: List Char)
    (declines: Parse.Declines p input):
    Parse.Declines (() => Parse.located p) input :=
  Parse.declinesMark
    (start =>
      let value := p()
      let finish := Parse.mark()
      { value, offset = start.offset, length = finish.offset - start.offset })
    input
    (start is => Parse.declinesBind p _ input declines)

-- `Parse.lexer blanks token`. What it reads is described by steps, one for
-- each token: the token's characters, the blanks after them, and its value.

--| What the steps of a lexer read, one after another.
def Parse.lexerReads: (steps: List (List Char, List Char, a)) → List Char
  | [] => []
  | [(word, space, _), ..steps] => word ++ space ++ Parse.lexerReads steps

--| The tokens that the steps of a lexer give, each with where it is read, the
--| first at `offset`.
def Parse.lexedSteps (offset: Nat): (steps: List (List Char, List Char, a)) → List (Parse.Located a)
  | [] => []
  | [(word, space, value), ..steps] =>
    [{ value, offset, length = word.length }, ..Parse.lexedSteps (offset + word.length + space.length) steps]

--| `Parse.lexer blanks token` reads the steps to the end of the input: `token`
--| reads each one's characters (never none) where its blanks come next,
--| `blanks` reads those where the next token comes, and at the end `token`
--| declines, which is what stops the lexer.
def Parse.LexerRuns (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a):
    (steps: List (List Char, List Char, a)) → Prop
  | [] => Parse.Declines token []
  | [(word, space, value), ..steps] =>
    word ≠ []
      ∧ Parse.Runs token word (space ++ Parse.lexerReads steps) value
      ∧ Parse.Runs blanks space (Parse.lexerReads steps) ()
      ∧ Parse.LexerRuns blanks token steps

--| The values of a lexer's tokens are those of its steps, wherever it starts.
theorem Parse.lexedStepsValues ∀ (offset: Nat) (steps: List (List Char, List Char, a)):
    (Parse.lexedSteps offset steps).map .value = steps.map (step => step.snd.snd) :=
  match steps with
    | [] => byComputing
    | [(word, space, _), ..later] => rewrite Parse.lexedStepsValues (offset + word.length + space.length) later

--| What a round of `lexer` does once it has its token.
-- A function of its own, and the round too, so that the proofs can name them.
def Parse.lexerSkip (blanks: () → {Parse Char} ()) (found: Parse.Located a): {Parse Char} Parse.Located a :=
  blanks()
  found

--| A round of `lexer`: a token, and the blanks after it.
def Parse.lexerRound (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a): {Parse Char} Parse.Located a :=
  Parse.lexerSkip blanks (Parse.located token)

--| A round of `lexer` reads a token and the blanks after it, and gives the
--| token with where it is.
theorem Parse.runsLexerRound ∀ (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a) (state: Parse.State Char)
    (word space rest: List Char) (value: a)
    (reads: Parse.Runs token word (space ++ rest) value)
    (skips: Parse.Runs blanks space rest ()):
    Parse.RunsFrom state (() => Parse.lexerRound blanks token) (word ++ space) rest {
      value,
      offset = state.at.offset,
      length = word.length
    } :=
  Parse.runsFromBindAt state
    (() => Parse.located token)
    (Parse.lexerSkip blanks)
    word
    space _ _ _ _
    byComputing
    (Parse.runsFromLocated state token word (space ++ rest) value reads)
    (middle restIs leftIs offsetIs =>
      Parse.runsOnMap (_ => { value, offset = state.at.offset, length = word.length }) skips middle)

--| The steps of a lexer as those of its `many` ([`Parse.ManyRunsAt`]).
def Parse.lexerRounds: (steps: List (List Char, List Char, a)) → List (List Char, Nat → Parse.Located a)
  | [] => []
  | [(word, space, value), ..steps] =>
    [(word ++ space, offset => { value, offset, length = word.length }), ..Parse.lexerRounds steps]

theorem Parse.lexerRoundsReads ∀ (steps: List (List Char, List Char, a)):
    Parse.joinReads (Parse.lexerRounds steps) = Parse.lexerReads steps :=
  match steps with
    | [] => byComputing
    | [(word, space, _), ..later] =>
      rewrite Parse.lexerRoundsReads later, List.appendAssoc word space (Parse.lexerReads later)

theorem Parse.lexerRoundsValues ∀ (offset: Nat) (steps: List (List Char, List Char, a)):
    Parse.stepValuesAt offset (Parse.lexerRounds steps) = Parse.lexedSteps offset steps :=
  match steps with
    | [] => byComputing
    | [(word, space, _), ..later] =>
      rewrite List.lengthAppend word space,
          <- Nat.addAssoc offset word.length space.length,
          Parse.lexerRoundsValues (offset + word.length + space.length) later

theorem Parse.lexerRoundsRun ∀ (blanks: () → {Parse Char} ())
    (token: () → {Parse Char} a) (steps: List (List Char, List Char, a))
    (runs: Parse.LexerRuns blanks token steps):
    Parse.ManyRunsAt (() => Parse.lexerRound blanks token) (Parse.lexerRounds steps) [] :=
  match steps with
    | [] =>
      Parse.declinesBind (() => Parse.located token) (Parse.lexerSkip blanks) [] (Parse.declinesLocated token [] runs)
    | [(word, space, value), ..later] =>
      let (some, reads, skips, others) := runs
      (
        (match word with | [] | [_, .._] => cases),
        (state =>
          rewrite Parse.lexerRoundsReads later, List.appendNil (Parse.lexerReads later) then
            Parse.runsLexerRound blanks token state word space (Parse.lexerReads later) value reads skips),
        Parse.lexerRoundsRun blanks token later others
      )

--| `Parse.lexer blanks token` on input that is some blanks, `before`, and then
--| tokens with blanks after each ([`Parse.LexerRuns`]): it reads all of it
--| and gives the tokens with where each is. About one state
--| (`Parse.RunsFrom`), since the offsets count from where the parse is.
--| [`Parse.runsTokensLexer`] is about a text read by `Parse.tokens`.
theorem Parse.runsLexer ∀ (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a) (before: List Char)
    (steps: List (List Char, List Char, a)) (state: Parse.State Char)
    (starts: Parse.Runs blanks before (Parse.lexerReads steps) ())
    (runs: Parse.LexerRuns blanks token steps):
    Parse.RunsFrom state
      (() => Parse.lexer blanks token)
      (before ++ Parse.lexerReads steps)
      []
      (Parse.lexedSteps (state.at.offset + before.length) steps) :=
  Parse.runsFromBind state blanks
    (_ => Parse.many (() => Parse.lexerRound blanks token))
    before
    (Parse.lexerReads steps) _
    []
    () _
    byComputing
    (rewrite List.appendNil (Parse.lexerReads steps) then starts)
    (middle restIs leftIs offsetIs =>
      rewrite <- offsetIs, <- Parse.lexerRoundsReads steps, <- Parse.lexerRoundsValues middle.at.offset steps then
        Parse.runsManyAt
          (() => Parse.lexerRound blanks token)
          (Parse.lexerRounds steps)
          []
          middle
          (Parse.lexerRoundsRun blanks token steps runs))

--| `lexeme` reads the input lexeme by lexeme, to its end: each step's
--| characters (never none) and value, read by `lexeme` given the characters
--| left, as `Parse.locatedToEnd` calls it.
def Parse.LexemesRun (lexeme: List Char → {Parse Char} a): (steps: List (List Char, a)) → Prop
  | [] => True
  | [(read, value), ..steps] =>
    read ≠ []
      ∧ Parse.Runs (() => lexeme (read ++ Parse.joinReads steps)) read (Parse.joinReads steps) value
      ∧ Parse.LexemesRun lexeme steps

--| The steps' values with where each is read, the first at `offset`.
def Parse.locatedSteps (offset: Nat): (steps: List (List Char, a)) → List (Parse.Located a)
  | [] => []
  | [(read, value), ..steps] =>
    [{ value, offset, length = read.length }, ..Parse.locatedSteps (offset + read.length) steps]

--| Every step's place, from the first, is at or after `offset`.
theorem Parse.locatedStepsFrom ∀ (offset: Nat) (steps: List (List Char, a)):
    List.All (located => offset ≤ located.offset) (Parse.locatedSteps offset steps) :=
  match steps with
    | [] => ()
    | [(read, value), ..later] => (
      (arithmetic),
      (List.allImplies
        (located => offset + read.length ≤ located.offset)
        (located => offset ≤ located.offset)
        (located above => arithmetic)
        (Parse.locatedSteps (offset + read.length) later)
        (Parse.locatedStepsFrom (offset + read.length) later))
    )

--| The steps' places rise: when every step reads something, each starts
--| before the next, so the offsets of `locatedSteps` are strictly
--| increasing.
--|
--| Proof idea: induction on the steps. The first is at `offset` and the
--| rest start at `offset + read.length`, above it since `read` is not
--| empty, and all at or after that (`locatedStepsFrom`).
theorem Parse.locatedStepsRising ∀ (offset: Nat) (steps: List (List Char, a))
    (nonEmpty: List.All (step => step.fst ≠ []) steps):
    List.Pairwise (earlier later => earlier.offset < later.offset) (Parse.locatedSteps offset steps) :=
  match steps, nonEmpty with
    | [], _ => ()
    | [(read, value), ..later], known =>
      match read, known with
        | [], known => (known.left byComputing).impossible
        | [char, ..chars], known => (
          (List.allImplies
            (located => offset + ([char, ..chars]).length ≤ located.offset)
            (located => offset < located.offset)
            (located above => arithmetic)
            (Parse.locatedSteps (offset + ([char, ..chars]).length) later)
            (Parse.locatedStepsFrom (offset + ([char, ..chars]).length) later)),
          (Parse.locatedStepsRising (offset + ([char, ..chars]).length) later known.right)
        )

--| The characters of the slices of `source` at the steps' places, one after
--| another, are what the steps read, when `source` is `before`, then what
--| the steps read, then `after`, and the first step is placed after
--| `before`.
theorem Parse.locatedStepsSlices ∀ (source: Text) (before: List Char) (steps: List (List Char, a)) (after: List Char)
    (made: source.toList = before ++ (Parse.joinReads steps ++ after)):
    List.concat
      ((Parse.locatedSteps before.length steps).map (located =>
        (source.slice located.offset (located.offset + located.length)).toList))
      = Parse.joinReads steps :=
  match steps with
    | [] => byComputing
    | [(read, value), ..later] =>
      let split: source.toList = before ++ (read ++ (Parse.joinReads later ++ after)) :=
        rewrite <- List.appendAssoc read (Parse.joinReads later) after then made
      let regrouped: source.toList = (before ++ read) ++ (Parse.joinReads later ++ after) :=
        rewrite List.appendAssoc before read (Parse.joinReads later ++ after) then split
      let rest := Parse.locatedStepsSlices source (before ++ read) later after regrouped
      let first := Eq.cong Text.toList (Text.sliceMiddle source before read (Parse.joinReads later ++ after) split)
      rewrite first, <- List.lengthAppend before read, rest

--| Lexemes cut from a source and joined give the source back: the slices
--| of `source` at the places of the steps that read all of it, joined, are
--| `source`. No character is lost, repeated or moved.
theorem Parse.locatedStepsCover ∀ (source: Text) (steps: List (List Char, a))
    (reads: source.toList = Parse.joinReads steps):
    Text.concat
      ((Parse.locatedSteps 0 steps).map (located => source.slice located.offset (located.offset + located.length)))
      = source :=
  let made: source.toList = [] ++ (Parse.joinReads steps ++ []) :=
    rewrite List.appendNil (Parse.joinReads steps) then reads
  let chars := Parse.locatedStepsSlices source [] steps [] made
  let mapped := List.mapMap (Parse.locatedSteps 0 steps) Text.toList (located =>
    source.slice located.offset (located.offset + located.length))
  let listed: (Text.concat
    ((Parse.locatedSteps 0 steps).map (located =>
      source.slice located.offset (located.offset + located.length)))).toList
    = source.toList :=
    rewrite Text.concatToList
          ((Parse.locatedSteps 0 steps).map (located => source.slice located.offset (located.offset + located.length))),
        mapped,
        chars then
      Eq.flipped reads
  let joined :=
    Text.concat
      ((Parse.locatedSteps 0 steps).map (located => source.slice located.offset (located.offset + located.length)))
  calc joined
    _ = Text.fromList joined.toList := Eq.flipped (Text.fromToList joined)
    _ = Text.fromList source.toList := Eq.cong Text.fromList listed
    _ = source := Text.fromToList source

--| `locatedToEndFrom` from a state at its `start` mark, with enough fuel
--| (more than the lexemes), after `found` (newest first): it gives them all.
theorem Parse.runsLocatedToEndFrom ∀ (lexeme: List Char → {Parse Char} a) (steps: List (List Char, a)) (fuel: Nat)
    (found: List (Parse.Located a)) (state: Parse.State Char)
    (runs: Parse.LexemesRun lexeme steps)
    (enough: steps.length < fuel):
    Parse.RunsFrom state
      (() => Parse.locatedToEndFrom fuel lexeme found state.at)
      (Parse.joinReads steps)
      []
      (found.reverse ++ Parse.locatedSteps state.at.offset steps) :=
  match steps, runs with
    | [], runs => starts honest =>
      match fuel with
        | Succ more =>
          let same := Parse.noteAt state (Expected "a token")
          Witness
            (state.note (Expected "a token")).at
            (Both
              (rewrite List.appendNil found.reverse, starts)
              (Both
                (rewrite same then starts)
                (Both (rewrite same then rewrite starts at honest then honest) (rewrite same))))
    | [(read, value), ..later], Both nonEmpty (Both runsLexeme runsLater) => starts honest =>
      match fuel, read with
        | Succ more, [] => (nonEmpty byComputing).impossible
        | Succ more, [char, ..chars] =>
          let whole: state.at.rest = [char, ..chars] ++ Parse.joinReads later :=
            rewrite List.appendNil ([char, ..chars] ++ Parse.joinReads later) at starts then starts
          let core :=
            Parse.runsFromBind state
              (() => lexeme state.at.rest)
              (found1 => Parse.locatedToEndRound more lexeme found state.at found1 Parse.mark())
              [char, ..chars]
              (Parse.joinReads later)
              ([char, ..chars] ++ Parse.joinReads later)
              []
              value
              (found.reverse ++ Parse.locatedSteps state.at.offset [([char, ..chars], value), ..later])
              byComputing
              (rewrite whole, List.appendNil (Parse.joinReads later) then runsLexeme)
              (middle atRest honest1 offset =>
                let moved: (middle.at.offset > state.at.offset) = True := arithmetic
                let sameLength: middle.at.offset - state.at.offset = Succ chars.length := arithmetic
                let offsetSame: middle.at.offset = state.at.offset + Succ chars.length := arithmetic
                let newest: Parse.Located a :=
                  { value, offset = state.at.offset, length = middle.at.offset - state.at.offset }
                let ih := Parse.runsLocatedToEndFrom lexeme later more [newest, ..found] middle runsLater arithmetic
                let step: Parse.locatedToEndRound more lexeme found state.at value middle.at
                  = Parse.locatedToEndFrom more lexeme [newest, ..found] middle.at :=
                  rewrite moved
                let result: [newest, ..found].reverse ++ Parse.locatedSteps middle.at.offset later
                  = found.reverse ++ Parse.locatedSteps state.at.offset [([char, ..chars], value), ..later] :=
                  rewrite List.reverseCons newest found,
                      List.appendAssoc found.reverse [newest] (Parse.locatedSteps middle.at.offset later),
                      sameLength,
                      offsetSame
                Parse.runsFromMark middle
                  (finish => Parse.locatedToEndRound more lexeme found state.at value finish)
                  (Parse.joinReads later)
                  []
                  (found.reverse ++ Parse.locatedSteps state.at.offset [([char, ..chars], value), ..later])
                  (rewrite step, <- result then ih))
          match core starts honest with
            | Witness m (Both ran others) => Witness m (Both (rewrite whole then ran) others)

--| An input has at least a character per lexeme (fuel for `locatedToEnd`).
theorem Parse.lexemeStepsShort ∀ (lexeme: List Char → {Parse Char} a) (steps: List (List Char, a))
    (runs: Parse.LexemesRun lexeme steps):
    steps.length ≤ (Parse.joinReads steps).length :=
  match steps, runs with
    | [], runs => byComputing
    | [(read, value), ..later], Both nonEmpty (Both runsLexeme runsLater) =>
      match read with
        | [] => (nonEmpty byComputing).impossible
        | [char, ..chars] =>
          let shorter := Parse.lexemeStepsShort lexeme later runsLater
          arithmetic [List.lengthAppend chars (Parse.joinReads later)]

--| `locatedToEnd lexeme` on input that `lexeme` reads lexeme by lexeme
--| ([`Parse.LexemesRun`]): it reads all of it and gives each lexeme's value
--| with its offset and length. About one state (`Parse.RunsFrom`), since the
--| offsets count from where the parse is.
theorem Parse.runsLocatedToEnd ∀ (lexeme: List Char → {Parse Char} a)
    (steps: List (List Char, a)) (state: Parse.State Char)
    (runs: Parse.LexemesRun lexeme steps):
    Parse.RunsFrom state
      (() => Parse.locatedToEnd lexeme)
      (Parse.joinReads steps)
      []
      (Parse.locatedSteps state.at.offset steps) :=
  starts honest =>
    let short := Parse.lexemeStepsShort lexeme steps runs
    let lengths: state.at.rest.length = (Parse.joinReads steps).length :=
      rewrite starts, List.appendNil (Parse.joinReads steps)
    Parse.runsFromMark state
      (start => Parse.locatedToEndFrom (start.left + 1) lexeme [] start)
      (Parse.joinReads steps)
      []
      (Parse.locatedSteps state.at.offset steps)
      (Parse.runsLocatedToEndFrom lexeme steps (state.at.left + 1) [] state runs arithmetic)
      starts
      honest

--| `Parse.tokens` where lexing all of the input gave `tokens` (as
--| `Parse.all` does, [`Parse.runsAll`]) and the parser reads all of them: it
--| gives the parser's value.
theorem Parse.runsTokens ∀ (input: Text) (lexer: () → {Parse Char} List (Parse.Located token))
    (parser: () → {Parse (Parse.Located token)} a) (tokens: List (Parse.Located token)) (v: a)
    (lexed: Fail.toResult (() => Parse.all input lexer) = Ok tokens)
    (runs: Parse.Runs parser tokens [] v):
    Fail.toResult (() => Parse.tokens input lexer parser) = Ok v :=
  rewrite Fail.toResultThen _ _, lexed, Parse.runsWhole tokens parser v runs

--| `Parse.tokens` with `Parse.lexer blanks token`, on a text that is some
--| blanks, `before`, and then tokens with blanks after each
--| ([`Parse.LexerRuns`]): where the parser reads those tokens, each with its
--| place, and gives `value`, so does the whole. For a proof that what a
--| program writes is read back; a parser that looks at the values alone is
--| told them by [`Parse.lexedStepsValues`].
theorem Parse.runsTokensLexer ∀ (input: Text) (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a)
    (parser: () → {Parse (Parse.Located a)} b) (before: List Char) (steps: List (List Char, List Char, a)) (value: b)
    (source: input.toList = before ++ Parse.lexerReads steps)
    (starts: Parse.Runs blanks before (Parse.lexerReads steps) ())
    (runs: Parse.LexerRuns blanks token steps)
    (parses: Parse.Runs parser (Parse.lexedSteps before.length steps) [] value):
    Fail.toResult (() => Parse.tokens input (() => Parse.lexer blanks token) parser) = Ok value :=
  Parse.runsTokens input
    (() => Parse.lexer blanks token)
    parser
    (Parse.lexedSteps before.length steps)
    value
    (Parse.runsFromAll input
      (() => Parse.lexer blanks token)
      (before ++ Parse.lexerReads steps)
      [] _
      (rewrite List.appendNil (before ++ Parse.lexerReads steps) then source)
      byComputing
      (Parse.runsLexer blanks token before steps (Parse.State.start input.toList) starts runs))
    parses

-- Tokens written with a separator between them, as a printer joins them.

--| The steps the lexer takes on tokens written with `separator` between them:
--| after each token but the last, the separator.
def Parse.separatedSteps (write: a → Text) (separator: Text): (tokens: List a) → List (List Char, List Char, a)
  | [] => []
  | [one] => [((write one).toList, [], one)]
  | [one, ..more] => [((write one).toList, separator.toList, one), ..Parse.separatedSteps write separator more]

--| The steps' values are the tokens.
theorem Parse.separatedStepsValues ∀ (write: a → Text) (separator: Text) (tokens: List a):
    (Parse.separatedSteps write separator tokens).map (step => step.snd.snd) = tokens :=
  match tokens with
    | [] | [_] => byComputing
    | [one, two, ..more] => rewrite Parse.separatedStepsValues write separator [two, ..more]

--| The steps read the tokens' texts joined with the separator.
theorem Parse.separatedStepsReads ∀ (write: a → Text) (separator: Text) (tokens: List a):
    (tokens.map write |> .joinWith separator).toList = Parse.lexerReads (Parse.separatedSteps write separator tokens) :=
  match tokens with
    | [] => byComputing
    | [one] => rewrite Text.joinWithSingle (write one) separator, List.appendNil (write one).toList
    | [one, two, ..more] =>
      let later: [two, ..more].map write ≠ [] := cases
      rewrite Text.joinWithConsNonEmpty (write one) ([two, ..more].map write) separator later,
          <- Parse.separatedStepsReads write separator [two, ..more]

--| What the steps read, for at least one token, starts with the first one's
--| text.
theorem Parse.separatedStepsStart ∀ (write: a → Text) (separator: Text) (first: a) (later: List a):
    ∃ (tail: List Char) => Parse.lexerReads (Parse.separatedSteps write separator [first, ..later])
      = (write first).toList ++ tail :=
  match later with
    | [] => Witness [] byComputing
    | [second, ..more] =>
      Witness (separator.toList ++ Parse.lexerReads (Parse.separatedSteps write separator [second, ..more])) byComputing

--| Tokens written with `separator` between them, as steps of
--| `Parse.lexer blanks token` ([`Parse.LexerRuns`]). For the tokens that are
--| `good`: each is written as at least one character, `token` reads those
--| where nothing follows (`readsLast`) and where the separator does
--| (`readsNext`), and `blanks` reads the separator where a token comes next.
--| At the end `blanks` reads nothing and `token` declines.
--|
--| Proof idea: induction on the tokens; what follows a separator starts with
--| the next token's text ([`Parse.separatedStepsStart`]).
theorem Parse.lexerRunsSeparated ∀ (write: a → Text) (separator: Text) (blanks: () → {Parse Char} ())
    (token: () → {Parse Char} a) (good: a → Prop) (tokens: List a)
    (all: List.All good tokens)
    (written: ∀ (one: a) => good one → (write one).toList ≠ [])
    (readsLast: ∀ (one: a) => good one → Parse.Runs token (write one).toList [] one)
    (readsNext: ∀ (one: a) (rest: List Char) => good one
      → Parse.Runs token (write one).toList (separator.toList ++ rest) one)
    (skips: ∀ (one: a) (rest: List Char) => good one
      → Parse.Runs blanks separator.toList ((write one).toList ++ rest) ())
    (skipsEnd: Parse.Runs blanks [] [] ())
    (ends: Parse.Declines token []):
    Parse.LexerRuns blanks token (Parse.separatedSteps write separator tokens) :=
  match tokens, all with
    | [], _ => ends
    | [one], all =>
      let (first, _) := all
      (written one first, readsLast one first, skipsEnd, ends)
    | [one, two, ..more], all =>
      let (first, others) := all
      let (second, _) := others
      let rest := Parse.lexerReads (Parse.separatedSteps write separator [two, ..more])
      let skipped: Parse.Runs blanks separator.toList rest () :=
        match Parse.separatedStepsStart write separator two more with
          | Witness tail starts => rewrite starts then skips two tail second
      (
        written one first,
        readsNext one rest first,
        skipped,
        Parse.lexerRunsSeparated write separator blanks token good
          [two, ..more]
          others
          written
          readsLast
          readsNext
          skips
          skipsEnd
          ends
      )

--| `Parse.tokens` with `Parse.lexer blanks token`, on tokens written with
--| `separator` between them (one blank, say): where the parser reads tokens
--| of those values, wherever each is, and gives `value`, so does the whole.
--| What it needs of each pass is what [`Parse.lexerRunsSeparated`] does, and
--| that `blanks` reads nothing where the first token starts (`starts`).
--| [`Parse.runsTokensLexer`] is about tokens with any blanks between them.
--|
--| Proof idea: the steps are [`Parse.separatedSteps`], which read the joined
--| text and have the tokens as their values.
theorem Parse.runsTokensSeparated ∀ (write: a → Text) (separator: Text) (blanks: () → {Parse Char} ())
    (token: () → {Parse Char} a) (parser: () → {Parse (Parse.Located a)} b) (good: a → Prop) (tokens: List a) (value: b)
    (all: List.All good tokens)
    (written: ∀ (one: a) => good one → (write one).toList ≠ [])
    (readsLast: ∀ (one: a) => good one → Parse.Runs token (write one).toList [] one)
    (readsNext: ∀ (one: a) (rest: List Char) => good one
      → Parse.Runs token (write one).toList (separator.toList ++ rest) one)
    (starts: ∀ (one: a) (rest: List Char) => good one → Parse.Runs blanks [] ((write one).toList ++ rest) ())
    (skips: ∀ (one: a) (rest: List Char) => good one
      → Parse.Runs blanks separator.toList ((write one).toList ++ rest) ())
    (skipsEnd: Parse.Runs blanks [] [] ())
    (ends: Parse.Declines token [])
    (parses: ∀ (read: List (Parse.Located a)) => read.map .value = tokens → Parse.Runs parser read [] value):
    Fail.toResult (() => Parse.tokens (tokens.map write |> .joinWith separator) (() => Parse.lexer blanks token) parser)
      = Ok value :=
  let steps := Parse.separatedSteps write separator tokens
  let started: Parse.Runs blanks [] (Parse.lexerReads steps) () := match tokens, all with
    | [], _ => skipsEnd
    | [one, ..more], all =>
      match Parse.separatedStepsStart write separator one more with
        | Witness tail startsWith => rewrite startsWith then starts one tail all.left
  Parse.runsTokensLexer
    (tokens.map write |> .joinWith separator)
    blanks
    token
    parser
    []
    steps
    value
    (Parse.separatedStepsReads write separator tokens)
    started
    (Parse.lexerRunsSeparated write separator blanks token good tokens all written readsLast readsNext skips skipsEnd
        ends)
    (parses _ (rewrite Parse.lexedStepsValues 0 steps, Parse.separatedStepsValues write separator tokens))
