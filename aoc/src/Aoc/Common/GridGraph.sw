--| A grid as a graph for std's searches (`Graph.breadthFirst`,
--| `Graph.distances`): from each position, a step to each neighbour that
--| can be stepped onto, costing what stepping onto it costs. The proofs that its
--| walks are the paths of `isPath`, costing the sum of what each position
--| stepped onto costs, are in `Aoc.Common.Proofs` (Proofs/GridGraph.sw).

namespace Aoc.Common
import Std (Bool, Eq, Exists, Graph, List, Nat, Numbering, Option, Void)

--| The graph whose edges step from a position to each neighbour that can
--| be stepped onto, costing `stepCost next` (`None`: it can't be stepped onto). The
--| graph's `vertices` must list every position that can be stepped onto
--| (`complete`); they are what makes the search end. `Grid.graph` and
--| `boxGraph` give them.
def stepGraph (stepCost: Position → Option Nat) (vertices: List Position)
    (complete: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → position ∈ vertices):
    Graph Position :=
  {
    edges = position => stepEdges stepCost position,
    vertices,
    listed = position next weight edge => stepEdgesListed stepCost vertices complete position next weight edge
  }

--| A step to each neighbour that can be stepped onto, with its cost.
def stepEdges (stepCost: Position → Option Nat) (position: Position): List (Position, Nat) :=
  position.neighbours.filterMap (next => stepCost next |> .map (cost => (next, cost)))

--| Each step leads to a position that can be stepped onto, so to one of the
--| vertices.
theorem stepEdgesListed ∀ (stepCost: Position → Option Nat) (vertices: List Position)
    (complete: ∀ (position: Position) (cost: Nat) => stepCost position = Some cost → position ∈ vertices)
    (position next: Position) (weight: Nat)
    (edge: (next, weight) ∈ stepEdges stepCost position):
    next ∈ vertices :=
  Exists.elim
    (List.anyMember _ position.neighbours
      (List.memFilterMapElim
        (other => stepCost other |> .map (cost => (other, cost)))
        (next, weight)
        position.neighbours
        edge))
    (other both =>
      match found: stepCost other with
        | None => Void.impossible (Option.noneNotSome (next, weight) both.right)
        | Some cost =>
          let same: (other, cost) = (next, weight) := Option.someInjective both.right
          rewrite <- Eq.cong Pair.fst same then complete other cost found)

--| Stepping onto a position of the first `height` rows and `width` columns
--| costs `cost` of it; nothing else can be stepped onto.
def boxStepCost (height width: Nat) (cost: Position → Nat) (position: Position): Option Nat :=
  if position.within height width then Some (cost position) else None

--| The graph of the first `height` rows and `width` columns, stepping onto each
--| position costing `cost` of it.
def boxGraph (height width: Nat) (cost: Position → Nat): Graph Position :=
  stepGraph (boxStepCost height width cost) (positions height width) (position c found =>
    boxStepCostListed height width cost position c found)

--| A position that can be stepped onto is one of the box's.
theorem boxStepCostListed ∀ (height width: Nat) (cost: Position → Nat) (position: Position) (c: Nat)
    (found: boxStepCost height width cost position = Some c):
    position ∈ positions height width :=
  match inside: position.within height width with | True => memPositionsOfWithin height width position inside

--| A position within the box is one of its positions.
theorem memPositionsOfWithin ∀ (height width: Nat) (position: Position)
    (inside: position.within height width = True):
    position ∈ positions height width :=
  match position with
    | { row, column } =>
      let below: row < height := inside.left
      let before: column < width := inside.right
      List.memFlatMapIntro
        (row => 0 ..< width |> .map (column => ({ row, column }: Position)))
        row
        { row, column }
        (0 ..< height)
        (List.memRangeFromIntro row height 0 (arithmetic) (arithmetic))
        (List.memMapIntro
          (0 ..< width)
          column
          (List.memRangeFromIntro column width 0 (arithmetic) (arithmetic))
          (column => ({ row, column }: Position)))

--| The graph of rows of cells: stepping onto a position costs `stepCost` of it and
--| its cell (`None`: it can't be stepped onto); off the rows, nothing can be
--| stepped onto. Its `vertices` are every cell's position, computed when the graph
--| is built: build it once.
def cellsGraph (rows: List (List a)) (stepCost: Position → a → Option Nat): Graph Position :=
  stepGraph (cellsStepCost rows stepCost) ((cells rows).map Pair.fst) (position c found =>
    cellsStepCostListed rows stepCost position c found)

--| The grid as a graph of steps between neighbouring cells (up, down, left
--| and right), each costing what stepping onto it costs. `stepCost position
--| cell` is the cost of stepping onto `position`, whose cell is `cell`:
--| `Some cost`, or `None` if it can't be stepped onto, such as a wall.
--| Positions off the grid can't be stepped onto. The vertices are worked out
--| when the graph is built, so build it once and reuse it.
def Grid.weightedGraph (grid: Grid a) (stepCost: Position → a → Option Nat): Graph Position :=
  cellsGraph grid.rows stepCost

--| The grid as a graph of single steps between neighbouring cells (up, down,
--| left and right): one step onto each neighbour whose cell is open
--| (`isOpen cell`, such as not a wall). Positions off the grid can't be
--| stepped onto. The vertices are worked out when the graph is built, so
--| build it once and reuse it.
def Grid.graph (grid: Grid a) (isOpen: a → Bool): Graph Position :=
  grid.weightedGraph (_ cell => if isOpen cell then Some 1 else None)

--| What stepping onto a position of the rows costs.
def cellsStepCost (rows: List (List a)) (stepCost: Position → a → Option Nat) (position: Position): Option Nat :=
  cellAt rows position |> .flatMap (stepCost position)

--| A position that can be stepped onto has a cell.
theorem cellsStepCostListed ∀ (rows: List (List a)) (stepCost: Position → a → Option Nat) (position: Position) (c: Nat)
    (found: cellsStepCost rows stepCost position = Some c):
    position ∈ (cells rows).map Pair.fst :=
  match at: cellAt rows position with
    | Some x => List.memMapIntro (cells rows) (position, x) (memCellsOfCellAt rows position x at) Pair.fst

--| The cell at a position is one of the cells.
theorem memCellsOfCellAt ∀ (rows: List (List a)) (position: Position) (x: a)
    (found: cellAt rows position = Some x):
    (position, x) ∈ cells rows :=
  match position with
    | { row, column } =>
      match r: rows.get row with
        | Some cells =>
          let inGrid := (List.memGridCells rows row column x).backward (Witness cells (Both r found))
          List.memMapIntro rows.gridCells ((row, column), x) inGrid (arg =>
            (({ row = arg.fst.fst, column = arg.fst.snd }: Position), arg.snd))

--| Numbers the positions of the first `height` rows and `width` columns row
--| by row, `row * width + column`, so that std's search keeps their costs
--| in an array: `(boxGraph height width cost).distances (numbering :=
--| boxNumbering height width) sources`. Positions outside the box have no number.
def boxNumbering (height width: Nat): Numbering Position := {
  size = height * width,
  number = position => if position.within height width then Some (position.row * width + position.column) else None,
  decode = number => Some { row = number / width, column = number % width },
  below = position number numbered => boxIndexBelow height width position number numbered,
  roundTrip = position number numbered => boxIndexRoundTrip height width position number numbered,
  onto = number small => boxIndexOnto height width number small
}

--| `boxNumbering` of the grid's rectangle: `(grid.weightedGraph stepCost).distances
--| (numbering := grid.numbering) sources`. Positions off the grid have no number.
def Grid.numbering (grid: Grid a): Numbering Position := boxNumbering grid.height grid.width

--| Every number below `height * width` is a position's within the box.
theorem boxIndexOnto ∀ (height width i: Nat)
    (small: i < height * width):
    ∃ (position: Position) => (if position.within height width then Some (position.row * width + position.column)
                               else None)
      = Some i :=
  let wide: width ≠ 0 := zero => (rewrite zero at small then arithmetic)
  let rowBelow: i / width < height := Nat.divLtOfLtMul i width height (arithmetic)
  let columnBelow: i % width < width := Nat.modLess i width wide
  let inside: ({ row = i / width, column = i % width }: Position).within height width = True :=
    Both rowBelow columnBelow
  Witness { row = i / width, column = i % width } (rewrite inside, (Nat.divModEq i width).flipped)

--| A position within the box is numbered below `height * width`.
theorem boxIndexBelow ∀ (height width: Nat) (position: Position) (number: Nat)
    (numbered: (if position.within height width then Some (position.row * width + position.column) else None)
      = Some number):
    number < height * width :=
  match position with
    | { row, column } =>
      match inside: ({ row, column }: Position).within height width with
        | True =>
          let below: row < height := inside.left
          let before: column < width := inside.right
          let rows := Nat.leMulRight (row + 1) height width (arithmetic)
          let spread: (row + 1) * width = row * width + width := algebra
          arithmetic [Option.someInjective numbered]

--| Decoding a position's number gives the position back.
theorem boxIndexRoundTrip ∀ (height width: Nat) (position: Position) (number: Nat)
    (numbered: (if position.within height width then Some (position.row * width + position.column) else None)
      = Some number):
    Some ({ row = number / width, column = number % width }: Position) = Some position :=
  match position with
    | { row, column } =>
      match inside: ({ row, column }: Position).within height width with
        | True =>
          let before: column < width := inside.right
          rewrite <- Option.someInjective numbered,
              Nat.modUnique (row * width + column) width row column before byComputing,
              Nat.mulAddDivSmall row width column before
