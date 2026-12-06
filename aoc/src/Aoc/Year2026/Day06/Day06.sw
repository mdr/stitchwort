namespace Aoc.Year2026.Day06
import Std (BiMap, Fail, Fin, IO, List, Nat, NonEmptyList, Parse, Set, Text, UndirectedGraph, Vec)
import Aoc.Common (Coords, Position, YDown, cells)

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

--| A corner light, and the neighbour below it: the other goes along the top.
type Corner = { light: LightId, below: LightId }

def Wiring.getArbitraryCorner (wiring: Wiring): {Fail} Corner :=
  wiring.vertices.toList.findMap (light =>
    (wiring.neighbours light).toList |> match some | [below, _] => { light, below })
    |> .orFail "no light has exactly two neighbours, so none is a corner"

def unplaced (placed lights: Set LightId): List LightId := lights.toList.filter (∉ placed)

--| How many lights lie between the middle light and each edge of the square the lights make.
def gridReach (wiring: Wiring): {Fail} Nat :=
  let count := wiring.vertices.size
  let side := count.sqrt
  if side * side != count then Fail.fail "${count} lights don't make a square"
  else if side % 2 == 0 then Fail.fail "a square of side ${side} has no middle light"
  else if side == 1 then Fail.fail "there is only one light"
  else side / 2

--| The side of a square with `reach` lights between its middle and each edge.
def sideFor (reach: Nat): Nat := 1 + 2 * reach

def middleOf (reach: Nat): Fin (sideFor reach) := Fin.ofNatLt (sideFor reach) reach arithmetic

type Row (side: Nat) = Vec LightId side

--| The lights in the square, row by row from the top.
type Grid (side: Nat) = Vec (Row side) side

--| The next `steps` lights along the border, going on from `current` away from `before`.
def walkOn (wiring: Wiring) (before current: LightId): (steps: Nat) → {Fail} Vec LightId steps
  | 0 => VNil
  | Succ fewer =>
    let next :=
      wiring.borderNeighbours current
        |> .filter (!= before)
        |> .only
        |> .orFail "the border doesn't go on in one way from light ${current.value}"
    VCons next (walkOn wiring current next fewer)

--| The `count` rows under `above`: under each light, its one neighbour not yet placed.
def rowsBelow (wiring: Wiring) (above: Row side) (placed: Set LightId): (count: Nat) → {Fail} Vec (Row side) count
  | 0 => VNil
  | Succ fewer =>
    let row := above.map (light =>
      unplaced placed (wiring.neighbours light)
        |> .only
        |> .orFail "light ${light.value} doesn't have one light under it")
    VCons row (rowsBelow wiring row (placed ∪ row.toList.toSet) fewer)

def layOut (wiring: Wiring): (side: Nat) → {Fail} Grid side
  | 0 => VNil
  | Succ last =>
    let corner := wiring.getArbitraryCorner
    let top: Row (Succ last) := VCons corner.light (walkOn wiring corner.below corner.light last)
    VCons top (rowsBelow wiring top top.toList.toSet last)

--| Where each light goes.
type Layout = BiMap Position LightId

def placeLights (grid: Grid side): {Fail} Layout :=
  cells (grid.toList.map .toList) |> .toBiMap |> .orFail "a light is placed twice"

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
  let reach := gridReach wiring
  let grid := layOut wiring (sideFor reach)
  (placeLights grid).checkFits wiring (sideFor reach)
  let middle := middleOf reach
  (grid.get middle).get middle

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
--| the first anchor and the next at another position settle the spacing, which must be positive, and
--| the offset, and every anchor must then agree.
def fitPlacement (anchored: List (Position, Coords YDown)) (orientation: Orientation): Option Placement :=
  match anchored with
    | [(first, firstAt), ..rest] =>
      match rest.find (((position, _)) => position != first) with
        | Some (second, secondAt) =>
          let oriented := orientation.apply first.toCoords
          let spacing := (firstAt.distance secondAt / oriented.distance (orientation.apply second.toCoords)).toInt
          let placement := { orientation, spacing, offset = firstAt - oriented.times spacing }
          if 0 < spacing && anchored.all ((position, at) => sameCoords (placement.place position) at) then
            Some placement
          else None
        | None => None
    | [] => None

def solvePart2 (manual: Manual) (anchors: List Anchor) (light: LightId): {Fail} Coords YDown :=
  let wiring := manual.toWiring
  let side := sideFor (gridReach wiring)
  let layout := placeLights (layOut wiring side)
  layout.checkFits wiring side
  let anchored := anchors.map (anchor => (layout.positionOf anchor.light, anchor.at))
  let placement :=
    orientations.filterMap (fitPlacement anchored)
      |> .only
      |> .orFail "no single orientation puts the anchors where they go"
  placement.place (layout.positionOf light)
