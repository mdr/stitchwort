-- SW-7371 specialised twin of `Aoc.Year2020.Day18.main`: the mechanical
-- twin (expressions-mechanical) with its combinators specialised by hand as
-- handler removal's stage 5 would compile them (handler-removal.md §7), and
-- nothing more. Each combinator is copied for the closures it is given
-- (`many` for `chainLeft`'s step, `chainLeft` for the operand and operator,
-- `recursive` for its body, `eachLine` and `whole` for the parser), `oneOf`'s
-- literal list of two alternatives is unrolled, and a callee's `Step` or
-- `Option` that its caller matches at once is not built: `optionalFrom`,
-- `optional`, `valueOr` and `manyRound` become branches of their caller.
--
-- The library's data is kept as the library has it: `Parse.State` and its
-- marks, every failure noted with `Parse.State.note`, `literal`'s
-- `Parse.Literal` built from the text, `pick`'s list of words (built from
-- the precedence at run time, so still searched by a loop), `many`'s list of
-- steps, reversed and folded by `Parse.chainFold`, and fuel for `many` and
-- `recursive`. The precedence levels are data, as in the plain twin.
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

-- The handler's answer, as in the mechanical twin.
type Step (a: Type) =
  | Done (value: a) (state: Parse.State Char)
  | Stopped (state: Parse.State Char)
  | Fatal (message: Text) (state: Parse.State Char)

-- Operations (Parse.runFrom's clauses), as in the mechanical twin.

def spanOp (passes: Char → Bool) (state: Parse.State Char): (List Char, Parse.State Char) :=
  let (taken, after) := state.at.rest.span passes
  (taken, state.advance after taken.length)

def literalOp (literal: Parse.Literal Char) (state: Parse.State Char): (Bool, Parse.State Char) :=
  match List.stripPrefixBy state.at.rest literal.items literal.same with
    | Some after => (True, state.advance after literal.items.length)
    | None => (False, state)

-- Library functions that take no parser: unchanged from the mechanical twin.

def expected (what: Text) (state: Parse.State Char): Step a := Stopped (state.note (Parse.Problem.Expected what))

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

def nat (state: Parse.State Char): Step Nat :=
  let at := state.at
  let run := digitRun (value := 0) (count := 0) at.rest
  if run.count == 0 then expected "a number" state
  else Done run.value { state | at = { rest = run.rest, offset = at.offset + run.count, left = at.left - run.count } }

def findLiteral (choices: List (Text, a)) (state: Parse.State Char): (Option (Text, a), Parse.State Char) :=
  match choices with
    | [] => (None, state)
    | [choice, ..others] =>
      match literalOp { items = choice.fst.toList, same = Text.sameChar } state with
        | (True, after) => (Some choice, after)
        | (False, after) => findLiteral others after

def pick (choices: NonEmptyList (Text, a)) (state: Parse.State Char): Step a :=
  let found := match literalOp { items = choices.head.fst.toList, same = Text.sameChar } state with
    | (True, after) => (Some choices.head, after)
    | (False, after) => findLiteral choices.tail after
  match found with
    | (Some (_, value), after) => Done value after
    | (None, after) => Stopped (after.note (Parse.Problem.Literals (choices.toList.map .fst)))

-- The program's own `operator`, unchanged.
def operator (operators: NonEmptyList Operator) (state: Parse.State Char): Step Operator :=
  pick (operators.map (operator => (operator.spaced, operator))) state

def Operator.node (operator: Operator): Expression → Expression → Expression := left right =>
  Operation operator left right

-- The specialised parser. `fuel` is `recursiveFuel`'s, `top` the levels
-- `recursive`'s body starts from, `levels` the ones left at this depth.

-- `recursiveFuel` copied for `Precedence.expression`'s body: the body's
-- `self` is this function at `more`.
def expression (fuel: Nat) (top: List (NonEmptyList Operator)) (state: Parse.State Char): Step Expression :=
  match fuel with
    | Zero => Fatal "`recursive`: the parser called itself without reading anything" state
    | Succ more => level more top top state

def level (fuel: Nat) (top levels: List (NonEmptyList Operator)) (state: Parse.State Char): Step Expression :=
  match levels with
    | [] => operand fuel top state
    | [operators, ..tighter] => chain fuel top operators tighter state

-- `oneOf` copied for its literal list of two alternatives, unrolled; the
-- first is tried as `optional` does, and a stop resets to the mark.
def operand (fuel: Nat) (top: List (NonEmptyList Operator)) (state: Parse.State Char): Step Expression :=
  let start := state.at
  match nat state with
    | Done value after => Done (Number value) after
    | Stopped after => bracketed fuel top { after | at = start }
    | Fatal message after => Fatal message after

-- `between "(" ")"` copied for `self`.
def bracketed (fuel: Nat) (top: List (NonEmptyList Operator)) (state: Parse.State Char): Step Expression :=
  match text "(" state with
    | Done _ afterOpening =>
      match expression fuel top afterOpening with
        | Done value afterValue =>
          match text ")" afterValue with
            | Done _ after => Done (Parenthesised value) after
            | Stopped after => Stopped after
            | Fatal message after => Fatal message after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

-- `chainLeft` copied for `level` at `tighter` as its operand and `operator`
-- as its operator.
def chain (fuel: Nat) (top: List (NonEmptyList Operator)) (operators: NonEmptyList Operator)
    (tighter: List (NonEmptyList Operator)) (state: Parse.State Char):
    Step Expression :=
  match level fuel top tighter state with
    | Done first afterFirst =>
      let start := afterFirst.at
      match steps (start.left + 1) fuel top operators tighter [] start afterFirst with
        | Done rest after => Done (Parse.chainFold first rest) after
        | Stopped after => Stopped after
        | Fatal message after => Fatal message after
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

-- `manyFrom` copied for `chainLeft`'s step, with `optionalFrom` and
-- `manyRound` as its branches: a stop anywhere in the step ends the list at
-- the mark.
def steps (rounds fuel: Nat) (top: List (NonEmptyList Operator)) (operators: NonEmptyList Operator)
    (tighter: List (NonEmptyList Operator)) (found: List (Expression → Expression → Expression, Expression))
    (before: Parse.Mark Char) (state: Parse.State Char):
    Step (List (Expression → Expression → Expression, Expression)) :=
  match rounds with
    | Zero => Done found.reverse state
    | Succ more =>
      match operator operators state with
        | Done matched afterOperator =>
          match level fuel top tighter afterOperator with
            | Done right afterRight =>
              let after := afterRight.at
              if after.offset > before.offset then
                steps more fuel top operators tighter [(Operator.node matched, right), ..found] after afterRight
              else Fatal "`many`: the parser matched without reading anything" afterRight
            | Stopped afterStop => Done found.reverse { afterStop | at = before }
            | Fatal message afterFatal => Fatal message afterFatal
        | Stopped afterStop => Done found.reverse { afterStop | at = before }
        | Fatal message afterFatal => Fatal message afterFatal

-- `Parse.whole` inside `Parse.runFrom`, copied for `Precedence.expression`.
def whole (chars: List Char) (top: List (NonEmptyList Operator)): Result Expression Parse.Failure :=
  let state := Parse.State.start chars
  match expression (state.at.left + 1) top state with
    | Done value after =>
      if after.at.left == 0 then Ok value else Err (after.note (Parse.Problem.Expected "the end")).failure
    | Stopped after => Err after.failure
    | Fatal message after => Err { offset = after.at.offset, messages = [message], expected = [], width = 0 }

-- `Parse.eachLine`, copied for the same parser.
def eachLine (input: Text) (top: List (NonEmptyList Operator)): {Fail} List Expression :=
  input.lines.withIndex.map ((index, line) =>
    let chars := line.toList
    match whole chars top with
      | Ok value => value
      | Err failure =>
        Fail.fail
          "line ${index + 1}, column ${failure.offset + 1}: ${failure.describe chars "the end of the line" "a line break"}")

def parseHomework (input: Text) (precedence: Precedence): {Fail} Homework :=
  { expressions = eachLine input precedence.levels }

def main(): {IO, Fail} () :=
  let input := IO.readAll()
  IO.print "Part 1: ${parseHomework input samePrecedence |> .sum}"
  IO.print "Part 2: ${parseHomework input additionFirst |> .sum}"
