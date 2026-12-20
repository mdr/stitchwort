-- SW-7241 mechanical twin of `Aoc.Year2024.Day03.main` (the `scan`
-- benchmark): the program's `Std.Parse` parser with the handlers removed by
-- hand, as a pass that copies effectful code for the handler around it
-- would (rethink §5.1). The library's algorithm is kept: `findAll` trying
-- the parser through `attempt` at every position and stepping one
-- character with `next` when it fails, `oneOf` trying `mul(` and then
-- `pick`'s words in order, `natDigits` reading all the digits in one pass
-- from a mark and resetting past them if they fit, otherwise failing where
-- it started, every failure noted in the state as `Parse.State.note` does
-- (with its message text built as the library builds it), and `Parse.all`
-- with `withFinalLineBreaks` and `end` around it. The pure parts of the
-- handler's clauses (`Parse.State.note`, `advance`, `failure`) are std's
-- own functions, called directly.
--
-- How each operation became plain code is as in expressions-mechanical:
-- span, next, literal, mark, reset and note return their result with the
-- new state; stop and fatal return `Stopped` or `Fatal`, which every caller
-- passes on; `optionalFrom`'s and `attemptFrom`'s handlers become a match
-- on their parser's `Step`. Parser arguments stay function values.
--
--   $ stitchwort run --native main.sw < INPUT

namespace Twin

import Std (Bool, Fail, IO, List, Nat, NonEmptyList, Option, Parse, Text)

type Instruction = | Mul (left: Nat) (right: Nat) | Do | Dont

def Instruction.result: Instruction → Nat
  | Mul left right => left * right
  | Do | Dont => 0

def solvePart1 (instructions: List Instruction): Nat := instructions.sumBy .result

type Tally = { enabled: Bool, total: Nat }

def Tally.start: Tally := { enabled = True, total = 0 }

def Tally.step (tally: Tally): Instruction → Tally
  | Mul left right => if tally.enabled then { tally | total = tally.total + left * right } else tally
  | Do => { tally | enabled = True }
  | Dont => { tally | enabled = False }

def solvePart2 (instructions: List Instruction): Nat := instructions.foldLeft Tally.start Tally.step |> .total

-- The handler's answer: a value and the state after it, or a stop or fatal
-- error with the state at that point.
type Step (a: Type) =
  | Done (value: a) (state: Parse.State Char)
  | Stopped (state: Parse.State Char)
  | Fatal (message: Text) (state: Parse.State Char)

-- Operations (Parse.runFrom's clauses).

def spanOp (passes: Char → Bool) (state: Parse.State Char): (List Char, Parse.State Char) :=
  let (taken, after) := state.at.rest.span passes
  (taken, state.advance after taken.length)

def literalOp (literal: Parse.Literal Char) (state: Parse.State Char): (Bool, Parse.State Char) :=
  match List.stripPrefixBy state.at.rest literal.items literal.same with
    | Some after => (True, state.advance after literal.items.length)
    | None => (False, state)

-- Library functions, each with its handler removed.

-- Parse.expected: note, then stop.
def expected (what: Text) (state: Parse.State Char): Step a := Stopped (state.note (Parse.Problem.Expected what))

-- Parse.text
def text (wanted: Text) (state: Parse.State Char): Step () :=
  match literalOp { items = wanted.toList, same = Text.sameChar } state with
    | (True, after) => Done () after
    | (False, after) => Stopped (after.note (Parse.Problem.Literal wanted))

-- Parse.optionalFrom: its handler forwards every operation to the outer one
-- and catches stop, resetting to `start`.
def optionalFrom (start: Parse.Mark Char) (parser: Parse.State Char → Step a) (state: Parse.State Char):
    Step (Option a) :=
  match parser state with
    | Done value after => Done (Some value) after
    | Stopped after => Done None { after | at = start }
    | Fatal message after => Fatal message after

-- Parse.optional
def optional (parser: Parse.State Char → Step a) (state: Parse.State Char): Step (Option a) :=
  optionalFrom state.at parser state

-- Parse.valueOr
def valueOr (found: Option a) (fallback: Parse.State Char → Step a) (state: Parse.State Char): Step a :=
  match found with
    | Some value => Done value state
    | None => fallback state

-- Parse.oneOfFrom
def oneOfFrom (first: Parse.State Char → Step a) (rest: List (Parse.State Char → Step a)) (state: Parse.State Char):
    Step a :=
  match rest with
    | [] => first state
    | [next, ..others] =>
      match optional first state with
        | Done found after => valueOr found (inner => oneOfFrom next others inner) after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after

-- Parse.oneOf
def oneOf (parsers: NonEmptyList (Parse.State Char → Step a)) (state: Parse.State Char): Step a :=
  oneOfFrom parsers.head parsers.tail state

-- Parse.between
def between (opening closing: Text) (parser: Parse.State Char → Step a) (state: Parse.State Char): Step a :=
  match text opening state with
    | Done _ afterOpening =>
      match parser afterOpening with
        | Done value afterValue =>
          match text closing afterValue with
            | Done _ after => Done value after
            | Stopped after => Stopped after
            | Fatal message after => Fatal message after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

-- List.find with an effectful test, copied for the handler: `literal`
-- threads the state through it.
def findLiteral (choices: List (Text, a)) (state: Parse.State Char): (Option (Text, a), Parse.State Char) :=
  match choices with
    | [] => (None, state)
    | [choice, ..others] =>
      match literalOp { items = choice.fst.toList, same = Text.sameChar } state with
        | (True, after) => (Some choice, after)
        | (False, after) => findLiteral others after

-- Parse.pick (NonEmptyList.find is `p head`, then List.find on the tail)
def pick (choices: NonEmptyList (Text, a)) (state: Parse.State Char): Step a :=
  let found := match literalOp { items = choices.head.fst.toList, same = Text.sameChar } state with
    | (True, after) => (Some choices.head, after)
    | (False, after) => findLiteral choices.tail after
  match found with
    | (Some (_, value), after) => Done value after
    | (None, after) => Stopped (after.note (Parse.Problem.Literals (choices.toList.map .fst)))

def nextOp (passes: Char → Bool) (state: Parse.State Char): (Option Char, Parse.State Char) := match state.at.rest with
  | [char, ..after] => if passes char then (Some char, state.advance after 1) else (None, state)
  | [] => (None, state)

-- Parse.fail: note the message, then stop.
def fail (message: Text) (state: Parse.State Char): Step a := Stopped (state.note (Parse.Problem.Message message))

-- Parse.satisfy
def satisfy (what: Text) (passes: Char → Bool) (state: Parse.State Char): Step Char := match nextOp passes state with
  | (Some char, after) => Done char after
  | (None, after) => expected what after

-- Parse.char
def char (wanted: Char) (state: Parse.State Char): Step () := match satisfy "'${wanted}'" (== wanted) state with
  | Done _ after => Done () after
  | Stopped after => Stopped after
  | Fatal message after => Fatal message after

-- Parse.digitRun: the digits at the start of `chars`, in one pass with no
-- list built, from what earlier digits already gave.
@[tailrec]
def digitRun (value count: Nat) (chars: List Char): Parse.DigitRun := match chars with
  | [char, ..after] =>
    if Parse.isDigit char then digitRun (value * 10 + (char.toNat - 48)) (count + 1) after
    else { value, count, rest = chars }
  | [] => { value, count, rest = [] }

-- Parse.natDigitsFailure
def natDigitsFailure (atLeast atMost count: Nat) (state: Parse.State Char): Step a :=
  let fewest := if atLeast == 0 then 1 else atLeast
  let wanted := if fewest == atMost then "a ${atMost}-digit number" else "a number of ${fewest} to ${atMost} digits"
  if atMost < count then fail "expected ${wanted}, got a ${count}-digit number" state else expected wanted state

-- Parse.natDigits
def natDigits (atLeast atMost: Nat) (state: Parse.State Char): Step Nat :=
  let at := state.at
  let run := digitRun (value := 0) (count := 0) at.rest
  if 0 < run.count ∧ atLeast ≤ run.count ≤ atMost then
    Done run.value { state | at = { rest = run.rest, offset = at.offset + run.count, left = at.left - run.count } }
  else natDigitsFailure atLeast atMost run.count state

-- Parse.attemptFrom: its handler forwards every operation and catches stop;
-- its return clause reads the mark.
def attemptFrom (start: Parse.Mark Char) (parser: Parse.State Char → Step a) (state: Parse.State Char):
    Step (Option (a, Bool)) :=
  match parser state with
    | Done value after =>
      let progressed: Bool := after.at.offset > start.offset
      Done (Some (value, progressed)) after
    | Stopped after => Done None { after | at = start }
    | Fatal message after => Fatal message after

-- Parse.attempt
def attempt (parser: Parse.State Char → Step a) (state: Parse.State Char): Step (Option (a, Bool)) :=
  attemptFrom state.at parser state

-- Parse.onFound
def onFound (found: Option a) (next: a → Parse.State Char → Step b)
    (done: Parse.State Char → Step b) (state: Parse.State Char):
    Step b :=
  match found with
    | Some value => next value state
    | None => done state

-- Parse.findAllFuel
def findAllFuel (fuel: Nat) (skipNoise: Parse.State Char → Step ()) (parser: Parse.State Char → Step a)
    (found: List a) (state: Parse.State Char):
    Step (List a) :=
  match fuel with
    | Zero => Done found.reverse state
    | Succ more =>
      match skipNoise state with
        | Done _ afterNoise =>
          match attempt parser afterNoise with
            | Done (Some (matched, progressed)) afterAttempt =>
              let foundNow := [matched, ..found]
              if progressed then findAllFuel more skipNoise parser foundNow afterAttempt
              else
                let (skipped, afterNext) := nextOp (char => True) afterAttempt
                onFound skipped
                  (skippedChar inner => findAllFuel more skipNoise parser foundNow inner)
                  (inner => Done foundNow.reverse inner)
                  afterNext
            | Done None afterAttempt =>
              let (skipped, afterNext) := nextOp (char => True) afterAttempt
              onFound skipped
                (skippedChar inner => findAllFuel more skipNoise parser found inner)
                (inner => Done found.reverse inner)
                afterNext
            | Stopped after => Stopped after
            | Fatal message after => Fatal message after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after

-- Parse.findAll
def findAll (parser: Parse.State Char → Step a) (state: Parse.State Char): Step (List a) :=
  findAllFuel (state.at.left + 1) (inner => Done () inner) parser [] state

-- Parse.newline
def newline (state: Parse.State Char): Step () := match literalOp { items = ['\n'], same = Text.sameChar } state with
  | (True, after) => Done () after
  | (False, after) =>
    match literalOp { items = ['\r', '\n'], same = Text.sameChar } after with
      | (True, afterBoth) => Done () afterBoth
      | (False, afterBoth) => expected "a line break" afterBoth

-- Parse.extraBlankLine
def extraBlankLine (start: Parse.Mark Char) (state: Parse.State Char): Step () :=
  match newline { state | at = start } with
    | Done _ after => Stopped (after.note (Parse.Problem.Message "expected the end of the input, got a blank line"))
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

-- Parse.withFinalLineBreaks
def withFinalLineBreaks (parser: Parse.State Char → Step a) (state: Parse.State Char): Step a := match parser state with
  | Done value afterValue =>
    let start := afterValue.at
    let (finalLineBreaks, after) := spanOp (char => char == '\n' ∨ char == '\r') afterValue
    if finalLineBreaks == [] then Done value (after.note (Parse.Problem.Expected "a line break"))
    else if finalLineBreaks == ['\n'] then Done value after
    else if finalLineBreaks == ['\r', '\n'] then Done value after
    else if start.left == finalLineBreaks.length then Done value after
    else
      match extraBlankLine start after with
        | Done _ afterBlank => Done value afterBlank
        | Stopped afterBlank => Stopped afterBlank
        | Fatal message afterBlank => Fatal message afterBlank
  | Stopped after => Stopped after
  | Fatal message after => Fatal message after

-- Parse.whole inside Parse.runFrom: the parser, then Parse.end.
def whole (chars: List Char) (parser: Parse.State Char → Step a): Result a Parse.Failure :=
  match parser (Parse.State.start chars) with
    | Done value after =>
      if after.at.left == 0 then Ok value else Err (after.note (Parse.Problem.Expected "the end")).failure
    | Stopped after => Err after.failure
    | Fatal message after => Err { offset = after.at.offset, messages = [message], expected = [], width = 0 }

-- Parse.all
def all (input: Text) (parser: Parse.State Char → Step a): {Fail} a :=
  let chars := input.toList
  match whole chars (state => withFinalLineBreaks parser state) with
    | Ok value => value
    | Err failure => Fail.fail (Parse.allMessage chars failure)

-- The program's own parser, as in Day03.sw.

def shortNumber (state: Parse.State Char): Step Nat := natDigits (atLeast := 1) (atMost := 3) state

def instruction (state: Parse.State Char): Step Instruction :=
  oneOf
    [
      inner =>
        between "mul(" ")"
          (afterOpening =>
            match shortNumber afterOpening with
              | Done left afterLeft =>
                match char ',' afterLeft with
                  | Done _ afterComma =>
                    match shortNumber afterComma with
                      | Done right afterRight => Done (Mul left right) afterRight
                      | Stopped after => Stopped after
                      | Fatal message after => Fatal message after
                  | Stopped after => Stopped after
                  | Fatal message after => Fatal message after
              | Stopped after => Stopped after
              | Fatal message after => Fatal message after)
          inner,
      inner => pick [("do()", Do), ("don't()", Dont)] inner
    ]
    state

def parseInstructions (memory: Text): {Fail} List Instruction := all memory (state => findAll instruction state)

def main(): {IO, Fail} () :=
  let instructions := parseInstructions IO.readAll()
  IO.print "Part 1: ${solvePart1 instructions}"
  IO.print "Part 2: ${solvePart2 instructions}"
