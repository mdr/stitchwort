namespace Aoc.Year2026.Day07
import Std (Char, Fail, IO, List, Map, Option, Parse, Result, Set, Text)
import Aoc.Common (Coords, Unoriented)

def main(): {IO, Fail} () :=
  let shovel := IO.readAll() |> parseInstructions |> solvePart1
  IO.print "Part 1: ${shovel.x},${shovel.y}"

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
def Descriptions.only (descriptions: Descriptions) (location: LocationName): Result Description Text :=
  match descriptions.get location with
    | Some [description] => Ok description
    | Some several => Err "location ${location.value} is described ${several.length} times"
    | None => Err "location ${location.value} is never described"

--| The locations found so far.
type Located = Map LocationName Coordinates

def halved (coordinates: Coordinates): Option Coordinates :=
  if coordinates.x % 2 == 0 ∧ coordinates.y % 2 == 0 then Some { x = coordinates.x / 2, y = coordinates.y / 2 }
  else None

--| `unvisited` holds the locations not on the way here, so meeting one that isn't means a loop.
def Descriptions.locate (descriptions: Descriptions) (unvisited: Set LocationName)
    (located: Located) (location: LocationName):
    Result (Coordinates, Located) Text
    decreasing unvisited.size
:=
  match located.get location, descriptions.only location with
    | Some coordinates, _ => Ok (coordinates, located)
    | None, Err problem => Err problem
    | None, Ok description =>
      if present: location ∈ unvisited then
        let rest := unvisited.remove location
        let fewer := Set.removeSmaller unvisited location present
        let found := match description with
          | At coordinates => Ok (coordinates, located)
          | OffsetFrom offset origin =>
            let fromOrigin := Descriptions.locate descriptions rest located origin
            fromOrigin.map (match
              | (start, after) => (start + offset, after))
          | Between first second =>
            let fromFirst := Descriptions.locate descriptions rest located first
            match fromFirst with
              | Err problem => Err problem
              | Ok (one, afterFirst) =>
                let fromSecond := Descriptions.locate descriptions rest afterFirst second
                match fromSecond with
                  | Err problem => Err problem
                  | Ok (other, afterSecond) =>
                    match halved (one + other) with
                      | Some middle => Ok (middle, afterSecond)
                      | None => Err "halfway between ${first.value} and ${second.value} isn't a whole point"
        found.map (match
          | (coordinates, after) => (coordinates, after.insert location coordinates))
      else Err "location ${location.value} depends on itself"

def shovel: LocationName := LocationName "SHOVEL"

def solvePart1 (instructions: List Instruction): {Fail} Coordinates :=
  let descriptions := Descriptions.fromInstructions instructions
  (Descriptions.locate descriptions descriptions.keySet Map.empty shovel).orFail.fst
