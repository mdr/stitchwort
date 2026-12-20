-- SW-7371 specialised twin of `Aoc.Year2024.Day03.main` (the `scan`
-- benchmark): the mechanical twin (scan-mechanical) with its combinators
-- specialised by hand as handler removal's stage 5 would compile them
-- (handler-removal.md §7), and nothing more. Each combinator is copied for
-- the closures it is given (`findAll` for `instruction` and its trivial
-- `skipNoise`, `attempt` for `instruction`, `between` for the arguments
-- parser, `satisfy` for `(== wanted)`, `next` for `char => True`,
-- `withFinalLineBreaks` and `all` for the parser), the literal lists of
-- alternatives are unrolled (`oneOf`'s two parsers, `pick`'s two words), and
-- a callee's `Step` or `Option` that its caller matches at once is not built:
-- `optional`, `valueOr`, `attemptFrom`'s `Option (a, Bool)` and `onFound`
-- become branches of their caller.
--
-- The library's data is kept as the library has it: `Parse.State` and its
-- marks, every failure noted with `Parse.State.note` (its message texts built
-- as the library builds them), `literal`'s `Parse.Literal` built from the
-- text, `natDigits` reading all the digits in one pass and taking its bounds
-- as arguments, `findAll`'s list of matches, and fuel.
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

def fail (message: Text) (state: Parse.State Char): Step a := Stopped (state.note (Parse.Problem.Message message))

-- Parse.digitRun: the digits at the start of `chars`, in one pass with no
-- list built, from what earlier digits already gave.
@[tailrec]
def digitRun (value count: Nat) (chars: List Char): Parse.DigitRun := match chars with
  | [char, ..after] =>
    if Parse.isDigit char then digitRun (value * 10 + (char.toNat - 48)) (count + 1) after
    else { value, count, rest = chars }
  | [] => { value, count, rest = [] }

def natDigitsFailure (atLeast atMost count: Nat) (state: Parse.State Char): Step a :=
  let fewest := if atLeast == 0 then 1 else atLeast
  let wanted := if fewest == atMost then "a ${atMost}-digit number" else "a number of ${fewest} to ${atMost} digits"
  if atMost < count then fail "expected ${wanted}, got a ${count}-digit number" state else expected wanted state

def natDigits (atLeast atMost: Nat) (state: Parse.State Char): Step Nat :=
  let at := state.at
  let run := digitRun (value := 0) (count := 0) at.rest
  if 0 < run.count ∧ atLeast ≤ run.count ≤ atMost then
    Done run.value { state | at = { rest = run.rest, offset = at.offset + run.count, left = at.left - run.count } }
  else natDigitsFailure atLeast atMost run.count state

def newline (state: Parse.State Char): Step () := match literalOp { items = ['\n'], same = Text.sameChar } state with
  | (True, after) => Done () after
  | (False, after) =>
    match literalOp { items = ['\r', '\n'], same = Text.sameChar } after with
      | (True, afterBoth) => Done () afterBoth
      | (False, afterBoth) => expected "a line break" afterBoth

def extraBlankLine (start: Parse.Mark Char) (state: Parse.State Char): Step () :=
  match newline { state | at = start } with
    | Done _ after => Stopped (after.note (Parse.Problem.Message "expected the end of the input, got a blank line"))
    | Stopped after => Stopped after
    | Fatal message after => Fatal message after

-- The specialised parser.

-- `char ','`: `satisfy` copied for `(== ',')`, with `next`'s test inlined.
-- The description is built where `satisfy` would use it.
def comma (state: Parse.State Char): Step () := match state.at.rest with
  | [char, ..after] => if char == ',' then Done () (state.advance after 1) else expected "'${','}'" state
  | [] => expected "'${','}'" state

def shortNumber (state: Parse.State Char): Step Nat := natDigits (atLeast := 1) (atMost := 3) state

-- `between "mul(" ")"` copied for the arguments parser, which is inlined.
def multiply (state: Parse.State Char): Step Instruction := match text "mul(" state with
  | Done _ afterOpening =>
    match shortNumber afterOpening with
      | Done left afterLeft =>
        match comma afterLeft with
          | Done _ afterComma =>
            match shortNumber afterComma with
              | Done right afterRight =>
                match text ")" afterRight with
                  | Done _ after => Done (Mul left right) after
                  | Stopped after => Stopped after
                  | Fatal message after => Fatal message after
              | Stopped after => Stopped after
              | Fatal message after => Fatal message after
          | Stopped after => Stopped after
          | Fatal message after => Fatal message after
      | Stopped after => Stopped after
      | Fatal message after => Fatal message after
  | Stopped after => Stopped after
  | Fatal message after => Fatal message after

-- `pick [("do()", Do), ("don't()", Dont)]`, its list unrolled.
def toggle (state: Parse.State Char): Step Instruction :=
  match literalOp { items = "do()".toList, same = Text.sameChar } state with
    | (True, after) => Done Do after
    | (False, afterDo) =>
      match literalOp { items = "don't()".toList, same = Text.sameChar } afterDo with
        | (True, after) => Done Dont after
        | (False, after) => Stopped (after.note (Parse.Problem.Literals ["do()", "don't()"]))

-- `oneOf` copied for its literal list of two alternatives, unrolled; the
-- first is tried as `optional` does, and a stop resets to the mark.
def instruction (state: Parse.State Char): Step Instruction :=
  let start := state.at
  match multiply state with
    | Done value after => Done value after
    | Stopped after => toggle { after | at = start }
    | Fatal message after => Fatal message after

-- `next (char => True)` then `onFound`, for `findAll`'s step past a
-- character.
def skipOne (more: Nat) (found: List Instruction) (state: Parse.State Char): Step (List Instruction) :=
  match state.at.rest with
    | [_, ..after] => findAllFuel more found (state.advance after 1)
    | [] => Done found.reverse state

-- `findAllFuel` copied for `instruction` and a `skipNoise` that does
-- nothing, with `attemptFrom` as its branches.
def findAllFuel (fuel: Nat) (found: List Instruction) (state: Parse.State Char): Step (List Instruction) :=
  match fuel with
    | Zero => Done found.reverse state
    | Succ more =>
      let start := state.at
      match instruction state with
        | Done matched afterAttempt =>
          let foundNow := [matched, ..found]
          if afterAttempt.at.offset > start.offset then findAllFuel more foundNow afterAttempt
          else skipOne more foundNow afterAttempt
        | Stopped after => skipOne more found { after | at = start }
        | Fatal message after => Fatal message after

-- `withFinalLineBreaks` copied for `findAll instruction`.
def instructions (state: Parse.State Char): Step (List Instruction) :=
  match findAllFuel (state.at.left + 1) [] state with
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

-- `Parse.all` with `Parse.whole` inside `Parse.runFrom`, copied for the
-- same parser.
def parseInstructions (memory: Text): {Fail} List Instruction :=
  let chars := memory.toList
  let result: Result (List Instruction) Parse.Failure := match instructions (Parse.State.start chars) with
    | Done value after =>
      if after.at.left == 0 then Ok value else Err (after.note (Parse.Problem.Expected "the end")).failure
    | Stopped after => Err after.failure
    | Fatal message after => Err { offset = after.at.offset, messages = [message], expected = [], width = 0 }
  match result with
    | Ok value => value
    | Err failure => Fail.fail (Parse.allMessage chars failure)

def main(): {IO, Fail} () :=
  let instructions := parseInstructions IO.readAll()
  IO.print "Part 1: ${solvePart1 instructions}"
  IO.print "Part 2: ${solvePart2 instructions}"
