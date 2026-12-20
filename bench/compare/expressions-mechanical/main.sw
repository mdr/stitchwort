-- SW-7241 mechanical twin of `Aoc.Year2020.Day18.main`: the program's
-- `Std.Parse` parser with the handlers removed by hand, as a pass that
-- copies effectful code for the handler around it would (rethink §5.1).
-- The library's algorithm is kept: marks, `oneOf` trying its alternatives
-- in order through `optional`, `many` through `optionalFrom`, `chainLeft`
-- building its list of steps and folding it, `pick` testing each word with
-- `literal`, `recursive` on fuel, every failure noted in the state exactly
-- as `Parse.State.note` does, and `eachLine` and `whole` around it. The
-- pure parts of the handler's clauses (`Parse.State.note`, `advance`,
-- `failure`) are std's own functions, called directly.
--
-- How each operation became plain code, with `Parse.runFrom`'s state an
-- ordinary argument:
--   span, next, literal, mark, reset, note: their clause always resumes
--     once, so the operation is a call that returns its result with the new
--     state (or, for mark, reset and note, just reads or rebuilds it);
--   stop, fatal: their clause never resumes, so they return `Stopped` or
--     `Fatal`, and every caller passes that on; "what to do next" is the
--     next line after a `Done`;
--   `optionalFrom`'s handler (forwards everything, catches stop): a match
--     on its parser's `Step`, `Stopped` becoming `None` at the mark.
-- Parser arguments (`() → {Parse Char} a`) stay function values, now
-- `Parse.State Char → Step a`: this twin removes the handlers and nothing
-- else, so it does not also specialise each combinator to its arguments.
--
--   $ stitchwort run --native main.sw < INPUT

namespace Twin

import Std (Fail, IO, List, Nat, NonEmptyList, Option, Parse, Text)

type Operator = | Plus | Times

def Operator.spaced: Operator → Text
  | Plus => " + "
  | Times => " * "

def Operator.apply: Operator → Nat → Nat → Nat
  | Plus, left, right => left + right
  | Times, left, right => left * right

type Expression =
  | Number (value: Nat)
  | Operation (operator: Operator) (left: Expression) (right: Expression)
  | Parenthesised (inner: Expression)

def Expression.value: Expression → Nat
  | Number value => value
  | Operation operator left right => operator.apply left.value right.value
  | Parenthesised inner => inner.value

type Precedence = { levels: List (NonEmptyList Operator) }

def samePrecedence: Precedence := { levels = [[Plus, Times]] }

def additionFirst: Precedence := { levels = [[Times], [Plus]] }

type Homework = { expressions: List Expression }

def Homework.sum (homework: Homework): Nat := homework.expressions.sumBy .value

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

-- Parse.digitRun: the digits at the start of `chars`, in one pass with no
-- list built, from what earlier digits already gave.
@[tailrec]
def digitRun (value count: Nat) (chars: List Char): Parse.DigitRun := match chars with
  | [char, ..after] =>
    if Parse.isDigit char then digitRun (value * 10 + (char.toNat - 48)) (count + 1) after
    else { value, count, rest = chars }
  | [] => { value, count, rest = [] }

-- Parse.nat
def nat (state: Parse.State Char): Step Nat :=
  let at := state.at
  let run := digitRun (value := 0) (count := 0) at.rest
  if run.count == 0 then expected "a number" state
  else Done run.value { state | at = { rest = run.rest, offset = at.offset + run.count, left = at.left - run.count } }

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

-- Parse.manyFrom
def manyFrom (fuel: Nat) (parser: Parse.State Char → Step a) (found: List a)
    (before: Parse.Mark Char) (state: Parse.State Char):
    Step (List a) :=
  match fuel with
    | Zero => Done found.reverse state
    | Succ more =>
      match optionalFrom before parser state with
        | Done result after => manyRound more parser found before result after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after

-- Parse.manyRound
def manyRound (more: Nat) (parser: Parse.State Char → Step a) (found: List a) (before: Parse.Mark Char)
    (result: Option a) (state: Parse.State Char):
    Step (List a) :=
  match result with
    | None => Done found.reverse state
    | Some value =>
      let after := state.at
      if after.offset > before.offset then manyFrom more parser [value, ..found] after state
      else Fatal "`many`: the parser matched without reading anything" state

-- Parse.many
def many (parser: Parse.State Char → Step a) (state: Parse.State Char): Step (List a) :=
  let start := state.at
  manyFrom (start.left + 1) parser [] start state

-- Parse.chainLeft
def chainLeft (operand: Parse.State Char → Step a)
    (operator: Parse.State Char → Step (a → a → a)) (state: Parse.State Char):
    Step a :=
  match operand state with
    | Done first afterFirst =>
      let step := (inner: Parse.State Char) =>
        match operator inner with
          | Done combine afterOperator =>
            match operand afterOperator with
              | Done right afterRight => Done (combine, right) afterRight
              | Stopped after => Stopped after
              | Fatal message after => Fatal message after
          | Stopped after => Stopped after
          | Fatal message after => Fatal message after
      match many step afterFirst with
        | Done rest after => Done (Parse.chainFold first rest) after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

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

-- Parse.recursiveFuel
def recursiveFuel (fuel: Nat) (body: (Parse.State Char → Step a) → Parse.State Char → Step a) (state: Parse.State Char):
    Step a :=
  match fuel with
    | Zero => Fatal "`recursive`: the parser called itself without reading anything" state
    | Succ more => body (inner => recursiveFuel more body inner) state

-- Parse.recursive
def recursive (body: (Parse.State Char → Step a) → Parse.State Char → Step a) (state: Parse.State Char): Step a :=
  recursiveFuel (state.at.left + 1) body state

-- Parse.whole inside Parse.runFrom: the parser, then Parse.end.
def whole (chars: List Char) (parser: Parse.State Char → Step a): Result a Parse.Failure :=
  match parser (Parse.State.start chars) with
    | Done value after =>
      if after.at.left == 0 then Ok value else Err (after.note (Parse.Problem.Expected "the end")).failure
    | Stopped after => Err after.failure
    | Fatal message after => Err { offset = after.at.offset, messages = [message], expected = [], width = 0 }

-- Parse.eachLine
def eachLine (input: Text) (parser: Parse.State Char → Step a): {Fail} List a :=
  input.lines.withIndex.map ((index, line) =>
    let chars := line.toList
    match whole chars parser with
      | Ok value => value
      | Err failure =>
        Fail.fail
          "line ${index + 1}, column ${failure.offset + 1}: ${failure.describe chars "the end of the line" "a line break"}")

-- The program's own parser, as in Day18.sw.

def operand (expression: Parse.State Char → Step Expression) (state: Parse.State Char): Step Expression :=
  oneOf
    [
      inner =>
        match nat inner with
          | Done value after => Done (Number value) after
          | Stopped after => Stopped after
          | Fatal message after => Fatal message after,
      inner =>
        match between "(" ")" expression inner with
          | Done value after => Done (Parenthesised value) after
          | Stopped after => Stopped after
          | Fatal message after => Fatal message after
    ]
    state

def operator (operators: NonEmptyList Operator) (state: Parse.State Char): Step Operator :=
  pick (operators.map (operator => (operator.spaced, operator))) state

def Operator.node (operator: Operator): Expression → Expression → Expression := left right =>
  Operation operator left right

def chain (operators: NonEmptyList Operator) (term: Parse.State Char → Step Expression) (state: Parse.State Char):
    Step Expression :=
  chainLeft term
    (inner =>
      match operator operators inner with
        | Done found after => Done (Operator.node found) after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after)
    state

def level (expression: Parse.State Char → Step Expression)
    (levels: List (NonEmptyList Operator)) (state: Parse.State Char):
    Step Expression :=
  match levels with
    | [] => operand expression state
    | [operators, ..tighter] => chain operators (inner => level expression tighter inner) state

def Precedence.expression (precedence: Precedence) (state: Parse.State Char): Step Expression :=
  recursive (self inner => level self precedence.levels inner) state

def parseHomework (input: Text) (precedence: Precedence): {Fail} Homework :=
  { expressions = eachLine input (state => precedence.expression state) }

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Part 1: ${parseHomework input samePrecedence |> .sum}"
  IO.print "Part 2: ${parseHomework input additionFirst |> .sum}"
