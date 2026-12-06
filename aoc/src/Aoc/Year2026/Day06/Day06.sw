namespace Aoc.Year2026.Day06
import Std (Fail, IO, List, Map, Nat, NonEmptyList, Parse, Set, Text)
import Aoc.Common (Position)

def main(): {IO, Fail} () :=
  let manual := IO.readAll() |> parseManual
  IO.print "Part 1: ${(solvePart1 manual).value}"

type LightId = new Nat

--| One line of the manual: a light and some of the lights it's wired to.
type Instruction = { light: LightId, connectedTo: NonEmptyList LightId }

type Manual = NonEmptyList Instruction

def parseManual (input: Text): {Fail} Manual :=
  input.lines.map parseInstruction |> .nonEmpty |> .orFail "the manual is empty"

def parseInstruction (line: Text): {Fail} Instruction := Parse.all line (() =>
  let light := parseLightId()
  Parse.char '-'
  let connectedTo := Parse.sepBy1 parseLightId (() => Parse.char ',')
  { light, connectedTo })

def parseLightId(): {Parse Char} LightId := LightId Parse.nat()

def Instruction.wires (instruction: Instruction): List (LightId, LightId) :=
  instruction.connectedTo.toList.map (other => (instruction.light, other))

--| Every light's neighbours, each wire counted from both ends.
type Wiring = { connections: Map LightId (Set LightId) }

def Wiring.fromManual (manual: Manual): Wiring :=
  { connections = Map.fromUndirectedEdges (manual.toList.flatMap .wires) }

def Wiring.lights (wiring: Wiring): List LightId := wiring.connections.keys

def Wiring.neighbours (wiring: Wiring) (light: LightId): Set LightId := wiring.connections.getOr light Set.empty

def Wiring.degree (wiring: Wiring) (light: LightId): Nat := (wiring.neighbours light).size

--| A light inside the grid has four neighbours; one on its border has fewer.
def interiorDegree: Nat := 4

def cornerDegree: Nat := 2

def Wiring.getArbitraryCorner (wiring: Wiring): {Fail} LightId :=
  wiring.lights.find (light => wiring.degree light == cornerDegree)
    |> .orFail "no light has exactly two neighbours, so none is a corner"

--| The lights placed so far, and where.
type Layout = { lights: Map Position LightId, placed: Set LightId }

def Layout.empty: Layout := { lights = Map.empty, placed = Set.empty }

def Layout.place (layout: Layout) (position: Position) (light: LightId): Layout :=
  { lights = layout.lights.insert position light, placed = layout.placed.insert light }

def Layout.fromPairs (pairs: List (Position, LightId)): Layout :=
  pairs.foldLeft Layout.empty (layout (position, light) => layout.place position light)

def Layout.at (layout: Layout) (position: Position): {Fail} LightId :=
  layout.lights.get position |> .orFail "nothing is placed at row ${position.row}, column ${position.column}"

def Layout.unplaced (layout: Layout) (lights: Set LightId): List LightId :=
  lights.toList.filter (light => light ∉ layout.placed)

def onlyOne (candidates: List LightId) (place: Position): {Fail} LightId := match candidates with
  | [light] => light
  | _ => Fail.fail "${candidates.length} lights could go at row ${place.row}, column ${place.column}, not one"

--| The side of the square the lights make, which must be odd for there to be a middle light.
def gridSide (wiring: Wiring): {Fail} Nat :=
  let count := wiring.lights.length
  let side := count.sqrt
  if side * side != count then Fail.fail "${count} lights don't make a square"
  else if side % 2 == 0 then Fail.fail "a square of side ${side} has no middle light"
  else if side == 1 then Fail.fail "there is only one light"
  else side

--| The `ring`th square ring in from the edge, clockwise from its top left corner.
def ringPositions (side ring: Nat): List Position :=
  let last := side - 1 - ring
  let top := (ring ..< last + 1).map (column => { row = ring, column })
  let right := (ring + 1 ..< last + 1).map (row => { row, column = last })
  let bottom := (ring ..< last).reverse.map (column => { row = last, column })
  let left := (ring + 1 ..< last).reverse.map (row => { row, column = ring })
  top ++ right ++ bottom ++ left

--| The neighbouring position one ring further out.
def outward (side ring: Nat) (position: Position): Position :=
  let last := side - 1 - ring
  if position.row == ring then { row = position.row - 1, column = position.column }
  else if position.column == last then { row = position.row, column = position.column + 1 }
  else if position.row == last then { row = position.row + 1, column = position.column }
  else { row = position.row, column = position.column - 1 }

--| Walks the outer ring from a corner: each next light is the one unplaced border neighbour of the last.
def walkBorder (wiring: Wiring) (layout: Layout) (previous: LightId):
    (remainingRingPositions: List Position) → {Fail} Layout
  | [] => layout
  | [position, ..rest] =>
    let next :=
      layout.unplaced (wiring.neighbours previous)
        |> .filter (light => wiring.degree light < interiorDegree)
        |> onlyOne position
    walkBorder wiring (layout.place position next) next rest

def layOutBorder (wiring: Wiring) (side: Nat): {Fail} Layout :=
  let corner := wiring.getArbitraryCorner
  match ringPositions side 0, (wiring.neighbours corner).toList with
    | [cornerPosition, alongTop, ..rest], [first, .._] =>
      let start := Layout.fromPairs [(cornerPosition, corner), (alongTop, first)]
      walkBorder wiring start first rest
    | _, _ => Fail.fail "the corner has no neighbours"

--| Fills a ring from the one outside it: each light there has one unplaced neighbour, the one inward.
def fillRing (wiring: Wiring) (side ring: Nat) (layout: Layout): (remainingRingPositions: List Position) → {Fail} Layout
  | [] => layout
  | [position, ..rest] =>
    let outside := layout.at (outward side ring position)
    let light := layout.unplaced (wiring.neighbours outside) |> onlyOne position
    fillRing wiring side ring (layout.place position light) rest

def fillRings (wiring: Wiring) (side: Nat) (layout: Layout): (rings: List Nat) → {Fail} Layout
  | [] => layout
  | [ring, ..rest] => fillRings wiring side (fillRing wiring side ring layout (ringPositions side ring)) rest

def layOut (wiring: Wiring) (side: Nat): {Fail} Layout :=
  fillRings wiring side (layOutBorder wiring side) (1 ..< side / 2 + 1)

def solvePart1 (manual: Manual): {Fail} LightId :=
  let wiring := Wiring.fromManual manual
  let side := gridSide wiring
  let middle := side / 2
  layOut wiring side |> .at { row = middle, column = middle }
