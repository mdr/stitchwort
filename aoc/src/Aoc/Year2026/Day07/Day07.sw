namespace Aoc.Year2026.Day07
import Std (Char, Fail, IO, List, Map, Option, Parse, Rat, Set, Text)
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

--| Every location's descriptions, in input order.
type Descriptions = Map LocationName (List Description)

def Descriptions.fromInstructions (instructions: List Instruction): Descriptions :=
  Map.fromListWith
    (instructions.map (instruction => (instruction.location, [instruction.description])))
    (later earlier => earlier ++ later)

--| Part 1 assumes, as the puzzle says, that each location is described once.
def Descriptions.only (descriptions: Descriptions) (location: LocationName): {Fail} Description :=
  match descriptions.get location with
    | Some [description] => description
    | Some several => Fail.fail "location ${location.value} is described ${several.length} times"
    | None => Fail.fail "location ${location.value} is never described"

--| The locations found so far.
type Located = Map LocationName Coordinates

def halved (coordinates: Coordinates): Option Coordinates :=
  if coordinates.x % 2 == 0 ∧ coordinates.y % 2 == 0 then Some { x = coordinates.x / 2, y = coordinates.y / 2 }
  else None

--| `unvisited` holds the locations not on the way here, so meeting one that isn't means a loop.
def Descriptions.locate (descriptions: Descriptions) (unvisited: Set LocationName)
    (located: Located) (location: LocationName):
    {Fail} (Coordinates, Located)
    decreasing unvisited.size
:=
  match located.get location with
    | Some coordinates => (coordinates, located)
    | None =>
      let description := descriptions.only location
      if present: location ∈ unvisited then
        let rest := unvisited.remove location
        let fewer := Set.removeSmaller unvisited location present
        let (coordinates, after) := match description with
          | At coordinates => (coordinates, located)
          | OffsetFrom offset origin =>
            let (start, after) := descriptions.locate rest located origin
            (start + offset, after)
          | Between first second =>
            let (one, afterFirst) := descriptions.locate rest located first
            let (other, afterSecond) := descriptions.locate rest afterFirst second
            let middle :=
              halved (one + other) |> .orFail "halfway between ${first.value} and ${second.value} isn't a whole point"
            (middle, afterSecond)
        (coordinates, after.insert location coordinates)
      else Fail.fail "location ${location.value} depends on itself"

def shovel: LocationName := LocationName "SHOVEL"

def solvePart1 (instructions: List Instruction): {Fail} Coordinates :=
  let descriptions := Descriptions.fromInstructions instructions
  (descriptions.locate descriptions.keySet Map.empty shovel).fst

--| The locations a description places its location by.
def Description.mentions (description: Description): List LocationName := match description with
  | At _ => []
  | OffsetFrom _ origin => [origin]
  | Between first second => [first, second]

--| Where a location is, exactly: halfway between two whole points is a place too.
type Place = { x: Rat, y: Rat }

instance Place.instVectorSpace: VectorSpace Place := {
  zero = { x = Rat.zero, y = Rat.zero },
  add = one other => { x = one.x + other.x, y = one.y + other.y },
  sub = one other => { x = one.x - other.x, y = one.y - other.y },
  scale = factor place => { x = factor * place.x, y = factor * place.y }
}

def Coordinates.toPlace (coordinates: Coordinates): Place :=
  { x = Rat.ofInt coordinates.x, y = Rat.ofInt coordinates.y }

--| `None` unless the place is a whole point.
def Place.toCoordinates (place: Place): Option Coordinates :=
  place.x.toIntChecked.flatMap (x => place.y.toIntChecked.map (y => { x, y }))

--| The instruction as an equation on places: `at` fixes the location, `from` fixes its
--| difference from the origin, and a midpoint doubled is the two ends added.
def Instruction.equation (instruction: Instruction): LinearEquation LocationName Place :=
  let location := instruction.location
  let two := Rat.ofNat 2
  match instruction.description with
    | At coordinates => LinearEquation.fromTerms [(location, Rat.one)] coordinates.toPlace
    | OffsetFrom offset origin => LinearEquation.fromTerms [(location, Rat.one), (origin, -Rat.one)] offset.toPlace
    | Between first second =>
      LinearEquation.fromTerms [(location, two), (first, -Rat.one), (second, -Rat.one)] Place.instVectorSpace.zero

--| Every instruction holds, each as a constraint of its own, so a conflict names it, and all
--| together, so what only the instructions taken together fix is settled too.
def locationsProblem (instructions: List Instruction): Problem LocationName Place :=
  let equations := instructions.map (.equation)
  {
    variables = equations.flatMap (.terms.keys) |> .toSet |> .toList,
    values = _ => Unrestricted,
    constraints = [..equations.map Constraint.linear, Constraint.linearSystem equations]
  }

def treasure: LocationName := LocationName "X"

def solvePart2 (instructions: List Instruction): {Fail} Coordinates := match (locationsProblem instructions).deduce with
  | Deduced known =>
    let place := known.get treasure |> .orFail "the instructions don't fix where X is"
    place.toCoordinates |> .orFail "X isn't at a whole point"
  | Conflict location constraint =>
    if constraint < instructions.length then Fail.fail "instruction ${constraint + 1} leaves ${location.value} nowhere"
    else Fail.fail "the instructions together leave ${location.value} nowhere"
