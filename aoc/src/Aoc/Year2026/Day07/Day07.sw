namespace Aoc.Year2026.Day07
import Std (Add, Char, Fail, IO, Iso, List, Neg, Parse, Rat, Sub, Text, VectorSpace)
import Aoc.Common (Constraint, Inference, LinearEquation, Problem, Values)

def main(): {IO, Fail} () :=
  let instructions := IO.readAll() |> parseInstructions
  let shovel := solvePart1 instructions
  IO.print "Part 1: ${shovel.x},${shovel.y}"
  let treasure := solvePart2 instructions
  IO.print "Part 2: ${treasure.x},${treasure.y}"

type LocationName = new Text

type Place = { x: Rat, y: Rat }

def Place.iso: Iso Place (Rat, Rat) := {
  to = place => (place.x, place.y),
  from = pair => { x = pair.fst, y = pair.snd },
  fromTo = place => byComputing,
  toFrom = pair => byComputing
}

instance Place.instAdd: Add Place := Add.transport Place.iso

instance Place.instSub: Sub Place := Sub.transport Place.iso

instance Place.instNeg: Neg Place := Neg.transport Place.iso

instance Place.instVectorSpace: VectorSpace Place Rat := VectorSpace.transport Place.iso

type Description =
  | At (place: Place)
  | OffsetFrom (offset: Place) (origin: LocationName)
  | Between (first: LocationName) (second: LocationName)

def Description.mentions (description: Description): List LocationName := match description with
  | At _ => []
  | OffsetFrom _ origin => [origin]
  | Between first second => [first, second]

type Instruction = { location: LocationName, description: Description }

def Instruction.equation (instruction: Instruction): LinearEquation LocationName Rat Place :=
  let location := instruction.location
  match instruction.description with
    | At place => LinearEquation.fromTerms [(location, 1)] place
    | OffsetFrom offset origin => LinearEquation.fromTerms [(location, 1), (origin, -1)] offset
    | Between first second => LinearEquation.fromTerms [(location, 2), (first, -1), (second, -1)] Add.zero

def Instruction.impossible (instruction: Instruction): Bool :=
  let equation := instruction.equation
  equation.terms.isEmpty && equation.constant != Add.zero

def parseInstructions (input: Text): {Fail} List Instruction :=
  def locationName(): {Parse Char} LocationName :=
    LocationName (Parse.takeWhile1 "a location name" Char.isAsciiUppercase)
  def place(): {Parse Char} Place :=
    let x := Parse.int().toRat
    Parse.char ','
    { x, y = Parse.int().toRat }
  def at(): {Parse Char} Description := At (Parse.text "at "; place())
  def between(): {Parse Char} Description :=
    Between (Parse.text "between "; locationName()) (Parse.text " and "; locationName())
  def offsetFrom(): {Parse Char} Description := OffsetFrom place() (Parse.text " from "; locationName())
  def instruction(): {Parse Char} Instruction :=
    let location := locationName()
    Parse.text " is "
    { location, description = Parse.oneOf [at, between, offsetFrom] }
  Parse.eachLine input instruction

def locationsProblem (instructions: List Instruction): Problem LocationName Place :=
  let equations := instructions.map (.equation)
  {
    variables = equations.flatMap (.terms.keys) |> .unique,
    values = _ => Unrestricted,
    constraints = [..equations.map Constraint.linear, Constraint.linearSystem equations]
  }

def validateInstructions (instructions: List Instruction): {Fail} () := instructions.withIndex.forEach (match
  | (index, instruction) =>
    Fail.ensure (!instruction.impossible) "instruction ${index + 1} leaves ${instruction.location.value} nowhere")

def locate (instructions: List Instruction) (location: LocationName): {Fail} Place :=
  validateInstructions instructions
  match (locationsProblem instructions).deduce with
    | Deduced known => known.get location |> .orFail "the instructions don't fix where ${location.value} is"
    | Conflict conflicted constraint =>
      if constraint < instructions.length then
        Fail.fail "instruction ${constraint + 1} leaves ${conflicted.value} nowhere"
      else Fail.fail "the instructions together leave ${conflicted.value} nowhere"

def solvePart1 (instructions: List Instruction): {Fail} Place := locate instructions (LocationName "SHOVEL")

def solvePart2 (instructions: List Instruction): {Fail} Place := locate instructions (LocationName "X")
