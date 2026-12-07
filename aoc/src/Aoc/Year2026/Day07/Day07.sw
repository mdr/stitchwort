namespace Aoc.Year2026.Day07
import Std (Char, Fail, IO, List, Option, Parse, Rat, Text)
import Aoc.Common (Constraint, Coords, Inference, LinearEquation, Problem, Unoriented, Values, VectorSpace)

def main(): {IO, Fail} () :=
  let instructions := IO.readAll() |> parseInstructions
  let shovel := solvePart1 instructions
  IO.print "Part 1: ${shovel.x},${shovel.y}"
  let treasure := solvePart2 instructions
  IO.print "Part 2: ${treasure.x},${treasure.y}"

type LocationName = new Text

type Coordinates = Coords Unoriented

--| Where a location is.
type Description =
  | At (coordinates: Coordinates)
  | OffsetFrom (offset: Coordinates) (origin: LocationName)
  | Between (first: LocationName) (second: LocationName)

--| One line of the instructions. A location may be described more than once.
type Instruction = { location: LocationName, description: Description }

def parseInstructions (input: Text): {Fail} List Instruction := Parse.eachLine input parseInstruction

def parseInstruction(): {Parse Char} Instruction :=
  let location := parseLocationName()
  Parse.text " is "
  { location, description = Parse.oneOf [parseAt, parseBetween, parseOffsetFrom] }

def parseLocationName(): {Parse Char} LocationName :=
  LocationName (Parse.takeWhile1 "a location name" Char.isAsciiUppercase)

def parseCoordinates(): {Parse Char} Coordinates :=
  let x := Parse.int()
  Parse.char ','
  { x, y = Parse.int() }

def parseAt(): {Parse Char} Description := At (Parse.text "at "; parseCoordinates())

def parseBetween(): {Parse Char} Description :=
  Between (Parse.text "between "; parseLocationName()) (Parse.text " and "; parseLocationName())

def parseOffsetFrom(): {Parse Char} Description :=
  OffsetFrom parseCoordinates() (Parse.text " from "; parseLocationName())

--| The locations a description places its location by.
def Description.mentions (description: Description): List LocationName := match description with
  | At _ => []
  | OffsetFrom _ origin => [origin]
  | Between first second => [first, second]

--| Where a location is, exactly: halfway between two whole points is a place too.
type Place = { x: Rat, y: Rat }

instance Place.instVectorSpace: VectorSpace Place := {
  zero = { x = 0, y = 0 },
  add = one other => { x = one.x + other.x, y = one.y + other.y },
  sub = one other => { x = one.x - other.x, y = one.y - other.y },
  scale = factor place => { x = factor * place.x, y = factor * place.y }
}

def Coordinates.toPlace (coordinates: Coordinates): Place := { x = coordinates.x.toRat, y = coordinates.y.toRat }

--| `None` unless the place is a whole point.
def Place.toCoordinates (place: Place): Option Coordinates :=
  place.x.toIntChecked.flatMap (x => place.y.toIntChecked.map (y => { x, y }))

--| The instruction as an equation on places: `at` fixes the location, `from` fixes its
--| difference from the origin, and a midpoint doubled is the two ends added.
def Instruction.equation (instruction: Instruction): LinearEquation LocationName Place :=
  let location := instruction.location
  match instruction.description with
    | At coordinates => LinearEquation.fromTerms [(location, 1)] coordinates.toPlace
    | OffsetFrom offset origin => LinearEquation.fromTerms [(location, 1), (origin, -1)] offset.toPlace
    | Between first second =>
      LinearEquation.fromTerms [(location, 2), (first, -1), (second, -1)] Place.instVectorSpace.zero

--| Every instruction holds, each as a constraint of its own, so a conflict names it, and all
--| together, so what only the instructions taken together fix is settled too.
def locationsProblem (instructions: List Instruction): Problem LocationName Place :=
  let equations := instructions.map (.equation)
  {
    variables = equations.flatMap (.terms.keys) |> .toSet |> .toList,
    values = _ => Unrestricted,
    constraints = [..equations.map Constraint.linear, Constraint.linearSystem equations]
  }

def shovel: LocationName := LocationName "SHOVEL"

def treasure: LocationName := LocationName "X"

--| Where the instructions put `location`, which must be a whole point.
def locate (instructions: List Instruction) (location: LocationName): {Fail} Coordinates :=
  match (locationsProblem instructions).deduce with
    | Deduced known =>
      let place := known.get location |> .orFail "the instructions don't fix where ${location.value} is"
      place.toCoordinates |> .orFail "${location.value} isn't at a whole point"
    | Conflict conflicted constraint =>
      if constraint < instructions.length then
        Fail.fail "instruction ${constraint + 1} leaves ${conflicted.value} nowhere"
      else Fail.fail "the instructions together leave ${conflicted.value} nowhere"

def solvePart1 (instructions: List Instruction): {Fail} Coordinates := locate instructions shovel

def solvePart2 (instructions: List Instruction): {Fail} Coordinates := locate instructions treasure
