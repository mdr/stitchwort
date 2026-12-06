namespace Aoc.Year2026.Day06
import Std (Fail, IO, List, Map, Nat, NonEmptyList, Parse, Set, Text, UndirectedGraph)
import Aoc.Common (Coords, Position, YDown)

def main(): {IO, Fail} () :=
  let manual := IO.readAll() |> parseManual
  IO.print "Part 1: ${(solvePart1 manual).value}"
  let found := solvePart2 manual anchors (light := LightId 2026)
  IO.print "Part 2: ${found.x},${found.y}"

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

type Wiring = UndirectedGraph LightId

def Manual.toWiring (manual: Manual): Wiring := UndirectedGraph.fromEdges (manual.toList.flatMap .wires)

--| A light inside the grid has four neighbours; one on its border has fewer.
def interiorDegree: Nat := 4

def cornerDegree: Nat := 2

def Wiring.getArbitraryCorner (wiring: Wiring): {Fail} LightId :=
  wiring.vertices.toList.find (light => wiring.degree light == cornerDegree)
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

def Layout.positionOf (layout: Layout) (light: LightId): {Fail} Position :=
  layout.lights.toList.find ((_, placed) => placed == light)
    |> .map Pair.fst
    |> .orFail "light ${light.value} isn't in the grid"

def Layout.unplaced (layout: Layout) (lights: Set LightId): List LightId :=
  lights.toList.filter (light => light ∉ layout.placed)

def onlyOne (candidates: List LightId) (place: Position): {Fail} LightId := match candidates with
  | [light] => light
  | _ => Fail.fail "${candidates.length} lights could go at row ${place.row}, column ${place.column}, not one"

--| The side of the square the lights make, which must be odd for there to be a middle light.
def gridSide (wiring: Wiring): {Fail} Nat :=
  let count := wiring.vertices.size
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
def walkBorder (wiring: Wiring) (start: Layout) (first: LightId) (remainingRingPositions: List Position):
    {Fail} Layout :=
  let (walked, _) := remainingRingPositions.foldLeft (start, first) ((layout, previous) position =>
    let next :=
      layout.unplaced (wiring.neighbours previous)
        |> .filter (light => wiring.degree light < interiorDegree)
        |> onlyOne position
    (layout.place position next, next))
  walked

def layOutBorder (wiring: Wiring) (side: Nat): {Fail} Layout :=
  let corner := wiring.getArbitraryCorner
  match ringPositions side 0, (wiring.neighbours corner).toList with
    | [cornerPosition, alongTop, ..rest], [first, .._] =>
      let start := Layout.fromPairs [(cornerPosition, corner), (alongTop, first)]
      walkBorder wiring start first rest
    | _, _ => Fail.fail "the corner has no neighbours"

--| Fills a ring from the one outside it: each light there has one unplaced neighbour, the one inward.
def fillRing (wiring: Wiring) (side: Nat) (outer: Layout) (ring: Nat): {Fail} Layout :=
  (ringPositions side ring).foldLeft outer (layout position =>
    let outside := layout.at (outward side ring position)
    layout.place position (layout.unplaced (wiring.neighbours outside) |> onlyOne position))

def layOut (wiring: Wiring) (side: Nat): {Fail} Layout :=
  (1 ..< side / 2 + 1).foldLeft (layOutBorder wiring side) (fillRing wiring side)

def solvePart1 (manual: Manual): {Fail} LightId :=
  let wiring := manual.toWiring
  let side := gridSide wiring
  let middle := side / 2
  layOut wiring side |> .at { row = middle, column = middle }

--| A light the manual says where to put, to orient the grid.
type Anchor = { light: LightId, at: Coords YDown }

def anchors: List Anchor := [
  { light = LightId 1, at = { x = 47, y = 30 } },
  { light = LightId 2, at = { x = 29, y = 59 } },
  { light = LightId 3, at = { x = 56, y = 35 } }
]

def fullTurn: Nat := 4

--| One of the square's eight symmetries: a reflection in the diagonal or not, then quarter turns.
type Orientation = { mirrored: Bool, quarters: Nat }

def orientations: List Orientation :=
  [for mirrored in [False, True], quarters in 0 ..< fullTurn => { mirrored, quarters }]

def Orientation.apply (orientation: Orientation) (coords: Coords YDown): Coords YDown :=
  let reflected := if orientation.mirrored then { x = coords.y, y = coords.x } else coords
  reflected.turned orientation.quarters

--| Where a grid position goes on the airfield: oriented, spaced out, then moved.
type Placement = {
  orientation: Orientation,
  spacing: Int,
  offset: Coords YDown
}

def Placement.place (placement: Placement) (position: Position): Coords YDown :=
  placement.offset + (placement.orientation.apply position.toCoords).times placement.spacing

def sameCoords (coords other: Coords YDown): Bool := coords.x == other.x && coords.y == other.y

--| The placement in this orientation that puts every anchored position where it's anchored, if any:
--| the first two settle the spacing and offset, and every anchor must then agree.
def fitPlacement (anchored: List (Position, Coords YDown)) (orientation: Orientation): Option Placement :=
  match anchored with
    | [(first, firstAt), (second, secondAt), .._] =>
      let oriented := orientation.apply first.toCoords
      let spacing := (firstAt.distance secondAt / oriented.distance (orientation.apply second.toCoords)).toInt
      let placement := { orientation, spacing, offset = firstAt - oriented.times spacing }
      if anchored.all ((position, at) => sameCoords (placement.place position) at) then Some placement else None
    | _ => None

def solvePart2 (manual: Manual) (anchors: List Anchor) (light: LightId): {Fail} Coords YDown :=
  let wiring := manual.toWiring
  let layout := layOut wiring (gridSide wiring)
  let anchored := anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))
  let placement :=
    orientations.filterMap (fitPlacement anchored)
      |> match
        | [only] => only
        | fits => Fail.fail "${fits.length} orientations put the anchors where they go, not one"
  placement.place (layout.positionOf light)
