namespace Aoc.Year2026.Day07
import Std (Char, Fail, IO, Int, List, Option, Parse, Rat, Text, VectorSpace)
import Aoc.Common (Constraint, Inference, LinearEquation, Problem, Values)

def main(): {IO, Fail} () :=
  let instructions := IO.readAll() |> parseInstructions
  let (shovelX, shovelY) := solvePart1 instructions
  IO.print "Part 1: ${shovelX},${shovelY}"
  let (treasureX, treasureY) := solvePart2 instructions
  IO.print "Part 2: ${treasureX},${treasureY}"

type LocationName = new Text

--| Where a location is.
type Description =
  | At (place: Place)
  | OffsetFrom (offset: Place) (origin: LocationName)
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

def parsePlace(): {Parse Char} Place :=
  let x := Parse.int().toRat
  Parse.char ','
  { x, y = Parse.int().toRat }

def parseAt(): {Parse Char} Description := At (Parse.text "at "; parsePlace())

def parseBetween(): {Parse Char} Description :=
  Between (Parse.text "between "; parseLocationName()) (Parse.text " and "; parseLocationName())

def parseOffsetFrom(): {Parse Char} Description := OffsetFrom parsePlace() (Parse.text " from "; parseLocationName())

--| The locations a description places its location by.
def Description.mentions (description: Description): List LocationName := match description with
  | At _ => []
  | OffsetFrom _ origin => [origin]
  | Between first second => [first, second]

--| Where a location is, exactly: halfway between two whole points is a place too.
type Place = { x: Rat, y: Rat }

theorem Place.ext ∀ (place other: Place) (sameX: place.x = other.x) (sameY: place.y = other.y): place = other :=
  match place, other with | { x, y }, { x = otherX, y = otherY } => rewrite sameX, sameY

def Place.origin: Place := { x = 0, y = 0 }

def Place.plus (place other: Place): Place := { x = place.x + other.x, y = place.y + other.y }

def Place.minus (place other: Place): Place := { x = place.x - other.x, y = place.y - other.y }

def Place.negate (place: Place): Place := { x = -place.x, y = -place.y }

--| Both coordinates times `factor`; the factor comes first because `VectorSpace.scale` does.
@[noReceiver]
def Place.scale (factor: Rat) (place: Place): Place := { x = factor * place.x, y = factor * place.y }

theorem Place.zeroPlus ∀ (place: Place): Place.origin.plus place = place := Place.ext _ _ (algebra) (algebra)

theorem Place.plusAssoc ∀ (place other third: Place): (place.plus other).plus third = place.plus (other.plus third) :=
  Place.ext _ _ (algebra) (algebra)

theorem Place.plusComm ∀ (place other: Place): place.plus other = other.plus place := Place.ext _ _ (algebra) (algebra)

theorem Place.minusPlus ∀ (place other: Place): (place.plus other).minus other = place :=
  Place.ext _ _ (algebra) (algebra)

theorem Place.negatePlus ∀ (place: Place): place.plus place.negate = Place.origin := Place.ext _ _ (algebra) (algebra)

instance Place.instAdd: Add Place :=
  { zero = Place.origin, add = Place.plus, zeroAdd = Place.zeroPlus, assoc = Place.plusAssoc, comm = Place.plusComm }

instance Place.instSub: Sub Place := { add = Place.instAdd, sub = Place.minus, addSub = Place.minusPlus }

instance Place.instNeg: Neg Place := { sub = Place.instSub, neg = Place.negate, addNeg = Place.negatePlus }

instance Place.instVectorSpace: VectorSpace Place Rat := {
  neg = Place.instNeg,
  scale = Place.scale,
  scaleOne = place => Place.ext _ _ (algebra) (algebra),
  scaleMul = factor other place => Place.ext _ _ (algebra) (algebra),
  scaleAdd = factor place other => Place.ext _ _ (algebra) (algebra),
  addScale = factor other place => Place.ext _ _ (algebra) (algebra)
}

--| `None` unless the place is a whole point.
def Place.whole (place: Place): Option (Int, Int) :=
  place.x.toIntChecked.flatMap (x => place.y.toIntChecked.map (y => (x, y)))

--| The instruction as an equation on places: `at` fixes the location, `from` fixes its
--| difference from the origin, and a midpoint doubled is the two ends added.
def Instruction.equation (instruction: Instruction): LinearEquation LocationName Rat Place :=
  let location := instruction.location
  match instruction.description with
    | At place => LinearEquation.fromTerms [(location, 1)] place
    | OffsetFrom offset origin => LinearEquation.fromTerms [(location, 1), (origin, -1)] offset
    | Between first second => LinearEquation.fromTerms [(location, 2), (first, -1), (second, -1)] Place.origin

--| Every instruction holds, each as a constraint of its own, so a conflict names it, and all
--| together, so what only the instructions taken together fix is settled too.
def locationsProblem (instructions: List Instruction): Problem LocationName Place :=
  let equations := instructions.map (.equation)
  {
    variables = equations.flatMap (.terms.keys) |> .toSet |> .toList,
    values = _ => Unrestricted,
    constraints = [..equations.map Constraint.linear, Constraint.linearSystem equations]
  }

--| Where the instructions put `location`, which must be a whole point.
def locate (instructions: List Instruction) (location: LocationName): {Fail} (Int, Int) :=
  match (locationsProblem instructions).deduce with
    | Deduced known =>
      let place := known.get location |> .orFail "the instructions don't fix where ${location.value} is"
      place.whole |> .orFail "${location.value} isn't at a whole point"
    | Conflict conflicted constraint =>
      if constraint < instructions.length then
        Fail.fail "instruction ${constraint + 1} leaves ${conflicted.value} nowhere"
      else Fail.fail "the instructions together leave ${conflicted.value} nowhere"

def solvePart1 (instructions: List Instruction): {Fail} (Int, Int) := locate instructions (LocationName "SHOVEL")

def solvePart2 (instructions: List Instruction): {Fail} (Int, Int) := locate instructions (LocationName "X")
