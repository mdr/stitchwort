namespace Aoc.Year2026.Day06
import Std (BiMap, Fail, IO, List, Nat, NonEmptyList, Parse, Set, Text, UndirectedGraph)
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

--| A light's neighbours that are on the border too: on the border, the one before it and the one after.
def Wiring.borderNeighbours (wiring: Wiring) (light: LightId): List LightId :=
  (wiring.neighbours light).toList.filter (other => wiring.degree other < interiorDegree)

--| A corner light, and one of its two neighbours, to go along the top.
type Corner = { light: LightId, alongTop: LightId }

def Wiring.getArbitraryCorner (wiring: Wiring): {Fail} Corner :=
  wiring.vertices.toList.findMap (light =>
    (wiring.neighbours light).toList
      |> match
        | [alongTop, _] => Some { light, alongTop }
        | _ => None)
    |> .orFail "no light has exactly two neighbours, so none is a corner"

def unplaced (placed lights: Set LightId): List LightId := lights.toList.filter (light => light ∉ placed)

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

--| The lights of a square ring, clockwise from its top left corner.
type Ring = NonEmptyList LightId

def borderLength (side: Nat): Nat := 4 * (side - 1)

def walkBorder (wiring: Wiring) (corner: Corner) (side: Nat): {Fail} Ring :=
  --| The next `steps` lights along the border, going on from `current` away from `before`.
  def walkOn (before current: LightId): (steps: Nat) → {Fail} List LightId
    | 0 => []
    | Succ fewer =>
      let next :=
        wiring.borderNeighbours current
          |> .filter (other => other != before)
          |> .only
          |> .orFail "the border doesn't go on in one way from light ${current.value}"
      [next, ..walkOn current next fewer]
  [corner.light, corner.alongTop, ..walkOn corner.light corner.alongTop (borderLength side - 2)]

--| The ring inside `outer`: each light on it has at most one unplaced neighbour, the one inward, and
--| the two next to a corner share theirs.
def Ring.inward (outer: Ring) (wiring: Wiring) (placed: Set LightId): {Fail} Ring :=
  outer.flatMap (light => unplaced placed (wiring.neighbours light))
    |> .unique
    |> .nonEmpty
    |> .orFail "no lights lie inside the ring"

--| The rings from the border in to the middle.
def layOut (wiring: Wiring) (side: Nat): {Fail} NonEmptyList Ring :=
  let border := walkBorder wiring wiring.getArbitraryCorner side
  let start: (NonEmptyList Ring, Set LightId) := ([border], border.toSet)
  let (rings, _) := (1 ..< side / 2 + 1).foldLeft start ((rings, placed) _ =>
    let inner := rings.last.inward wiring placed
    (rings.appendList [inner], placed ∪ inner.toSet))
  rings

--| Where each light goes: each ring's lights at its positions, in order.
type Layout = BiMap Position LightId

def placeLights (rings: NonEmptyList Ring) (side: Nat): {Fail} Layout :=
  rings.toList.withIndex.flatMap ((ring, lights) => (ringPositions side ring).zip lights.toList)
    |> .toBiMap
    |> .orFail "a light is placed twice"

--| The positions next to `position` inside the square.
def gridNeighbours (side: Nat) (position: Position): List Position := position.neighbours.filter (.within side side)

--| Whether the layout fills the square, and every light's wires go to exactly the lights next to it.
def Layout.fitsWiring (layout: Layout) (wiring: Wiring) (side: Nat): Bool :=
  layout.size == side * side
    && layout.toList.all ((position, light) =>
      (wiring.neighbours light).toList == ((gridNeighbours side position).filterMap layout.get).toSet.toList)

def Layout.checkFits (layout: Layout) (wiring: Wiring) (side: Nat): {Fail} () :=
  if layout.fitsWiring wiring side then () else Fail.fail "the wires don't make a grid"

def solvePart1 (manual: Manual): {Fail} LightId :=
  let wiring := manual.toWiring
  let side := gridSide wiring
  let rings := layOut wiring side
  let middle := rings.last.only |> .orFail "the middle ring isn't a single light"
  (placeLights rings side).checkFits wiring side
  middle

def Layout.positionOf (layout: Layout) (light: LightId): {Fail} Position :=
  layout.keyOf light |> .orFail "light ${light.value} isn't in the grid"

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
--| the first two settle the spacing, which must be positive, and the offset, and every anchor must then agree.
def fitPlacement (anchored: List (Position, Coords YDown)) (orientation: Orientation): Option Placement :=
  match anchored with
    | [(first, firstAt), (second, secondAt), .._] =>
      let oriented := orientation.apply first.toCoords
      let spacing := (firstAt.distance secondAt / oriented.distance (orientation.apply second.toCoords)).toInt
      let placement := { orientation, spacing, offset = firstAt - oriented.times spacing }
      if 0 < spacing && anchored.all ((position, at) => sameCoords (placement.place position) at) then Some placement
      else None
    | _ => None

def solvePart2 (manual: Manual) (anchors: List Anchor) (light: LightId): {Fail} Coords YDown :=
  let wiring := manual.toWiring
  let side := gridSide wiring
  let layout := placeLights (layOut wiring side) side
  layout.checkFits wiring side
  let anchored := anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))
  let placement :=
    orientations.filterMap (fitPlacement anchored)
      |> .only
      |> .orFail "no single orientation puts the anchors where they go"
  placement.place (layout.positionOf light)
