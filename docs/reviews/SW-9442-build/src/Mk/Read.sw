--| Reading the two files.
--|
--| A rule is a line `target: need need …`, and the indented lines under it are
--| its commands. A stamp is a line `name number`. Blank lines and lines whose
--| first mark is `#` are skipped. The needs of `.phony` are targets that make no
--| file, as in make.
namespace Mk
import Std (List, Map, Option, Set, Text, Throw)

type Rule = { needs: List Text, commands: List Text, line: Nat }

type Problem =
  | RuleTwice (target: Text) (firstLine: Nat)
  | NotARule (text: Text)
  | StrayCommand (text: Text)
  | NotAStamp (text: Text)
  | BadNumber (text: Text)
  | StampTwice (name: Text)

type Mistake = { line: Nat, problem: Problem }

def Problem.describe: Problem → Text
  | RuleTwice target firstLine => "a second rule for '${target}': the first is on line ${firstLine}"
  | NotARule text => "not a rule: expected 'target: needs', got '${text}'"
  | StrayCommand text => "a command with no rule above it: '${text}'"
  | NotAStamp text => "not a stamp: expected 'name number', got '${text}'"
  | BadNumber text => "not a whole number: '${text}'"
  | StampTwice name => "a second stamp for '${name}'"

def isSkipped (line: Text): Bool := line.trim == "" || line.trim.startsWith "#"

def isIndented (line: Text): Bool := line.startsWith " " || line.startsWith "\t"

--| The lines that say something, each with its number, counted from 1.
def sayingLines (text: Text): List (Nat, Text) :=
  text.lines.withIndex.filterMap (match some | (index, line) if !(isSkipped line) => (index + 1, line))

type Rules = { rules: Map Text Rule, phony: Set Text }

type Reading = { rules: Map Text Rule, phony: Set Text, current: Option Text }

def Reading.step (reading: Reading) (numbered: (Nat, Text)): {Throw Mistake} Reading :=
  let (line, text) := numbered
  if isIndented text then
    match reading.current with
      | None => Throw.throw { line, problem = StrayCommand text.trim }
      | Some target =>
        { reading | rules = reading.rules.adjust target (rule => { rule | commands = [..rule.commands, text.trim] }) }
  else
    match text.split ':' |> .map .words with
      | [[".phony"], names] => { reading | phony = reading.phony ∪ names.toSet, current = None }
      | [[target], needs] =>
        match reading.rules.get target with
          | Some first => Throw.throw { line, problem = RuleTwice target first.line }
          | None =>
            { reading | rules = reading.rules.insert target { needs, commands = [], line }, current = Some target }
      | _ => Throw.throw { line, problem = NotARule text.trim }

def readRules (text: Text): {Throw Mistake} Rules :=
  let start: Reading := { rules = Map.empty, phony = Set.empty, current = None }
  let { rules, phony, .. } := (sayingLines text).foldLeft start Reading.step
  { rules, phony }

def Rules.graph (rules: Rules): Graph := rules.rules.map .needs

def readStamp (stamps: Stamps) (numbered: (Nat, Text)): {Throw Mistake} Stamps :=
  let (line, text) := numbered
  match text.words with
    | [name, number] =>
      let Some time := number.toNat else Throw.throw { line, problem = BadNumber number }
      if name ∈ stamps then Throw.throw { line, problem = StampTwice name }
      stamps.insert name time
    | _ => Throw.throw { line, problem = NotAStamp text.trim }

def readStamps (text: Text): {Throw Mistake} Stamps := (sayingLines text).foldLeft Map.empty readStamp
