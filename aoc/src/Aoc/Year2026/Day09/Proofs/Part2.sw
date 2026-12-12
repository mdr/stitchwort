--| Part 2 against the spec: `solvePart2` answers with the print time of the board's only single-loop
--| repair, and answers whenever there is exactly one.

namespace Aoc.Year2026.Day09.Proofs.Part2
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Year2026.Day09.Proofs (
  agreesFlip,
  candidateIff,
  meetsIff,
  repairPossibleGet,
  repairSide,
  deducedIff,
  printTimeMeans,
  problemLawful,
  repairSolution,
  variablesIff
)
import Aoc.Year2026.Day09.Proofs.Loop (..)
import Aoc.Year2026.Day09.Proofs.Parse (parseComplete, parseSketched)
import Aoc.Common (Direction, Grid, Position, directions)
import Aoc.Common (
  Among,
  Complete,
  Completeness,
  Constraint,
  ConstraintProblem,
  Deduced,
  FewestCandidates,
  Conflict,
  Propagator,
  Unbounded
)
import Aoc.Common.Proofs (..)
import Aoc.Common.Proofs.Consistency (..)
import Std (Bool, DecEq, Eq, Fail, Graph, Iff, List, Map, Nat, Option, Relation, Result, Set, Text, Void)

--| The tiles that hold a trace, as `solvePart2` lists them.
def traceTiles (grid: Grid Tile): Set Position := (Board.ofGrid grid).unobstructedPositions.toSet

--| `known`'s traces are in `shapes`, with the same shapes.
def Within (known shapes: Map Position Shape): Prop :=
  ∀ (position: Position) (shape: Shape) => known.get position = Some shape → shapes.get position = Some shape

--| What `settlePockets` keeps true of what it knows, round after round.
type Settled (grid: Grid Tile) (known: Map Position Shape): Prop = {
  --| Every trace known is on a tile that holds one.
  held: ∀ (position ∈ known) => HoldsTrace grid position,
  --| An undamaged trace keeps its shape.
  kept: ∀ (position: Position) (shape own: Shape) => known.get position = Some shape
    → grid.at position = Some (Trace own)
    → shape = own,
  --| Every single-loop repair has the traces known.
  inEveryLoop: ∀ (other: Map Position Shape) => SingleLoop grid other → Within known other
}

-- Part 1's deductions start part 2

theorem deduceSettled ∀ (grid: Grid Tile) (known: Map Position Shape)
    (deduced: (Board.ofGrid grid).asConstraintProblem.deduce = Deduced known):
    Settled grid known :=
  let problem := (Board.ofGrid grid).asConstraintProblem
  let (final, run) := ConstraintProblem.deducePropagated problem known deduced
  {
    held = position member =>
      let (shape, got) := Map.getOfContains known position member
      (variablesIff grid position).forward
        (ConstraintProblem.deducedVariables problem known deduced position shape got),
    kept = position shape own got traced =>
      let ((_, supported, possible), _) := (deducedIff grid known final position shape run).forward got
      (supported position shape possible).right.left own traced,
    inEveryLoop = other loop position shape got =>
      ConstraintProblem.deduceForced problem known other position shape
        (problemLawful grid)
        deduced
        (repairSolution grid other loop.left)
        got
  }

-- Settling the pockets

-- One round of pocket solving

theorem openMeans ∀ (grid: Grid Tile) (known: Map Position Shape) (position: Position):
    position ∈ (Board.ofGrid grid).openTiles known ↔ HoldsTrace grid position ∧ position ∉ known :=
  let traced := variablesIff grid position
  calc (position ∈ (Board.ofGrid grid).openTiles known)
    _ ↔ (position ∈ traceTiles grid ∧ (position ∉ known: Bool) = True) :=
      Set.containsFilterIff (traceTiles grid) position (tile => tile ∉ known)
    _ ↔ (HoldsTrace grid position ∧ position ∉ known) := {
      forward = (listed, missing) => (traced.forward listed, held => cases),
      backward = (holds, missing) =>
        (
          traced.backward holds,
          match c: known.contains position with
            | True => Void.impossible (missing c)
            | False => byComputing
        )
    }

--| The pockets are made of open tiles.
theorem pocketWithin ∀ (open pocket: Set Position) (position: Position)
    (member: pocket ∈ (Graph.fromNeighbours
      (position => directions.filterMap position.step |> .filter (∈ open))
      open.toList).components)
    (inside: position ∈ pocket):
    position ∈ open :=
  (Set.memToList open position).forward (Graph.componentsListed _ pocket member position inside)

--| A shape a pocket's completions agree on is in all of them, and there is one.
theorem agreedMem ∀ (pocket: Set Position) (found: List (Map Position Shape)) (position: Position) (shape: Shape)
    (agreed: (position, shape) ∈ agreedShapes pocket found):
    position ∈ pocket
      ∧ (∃ (completion ∈ found) => completion.get position = Some shape)
      ∧ ∀ (completion ∈ found) => completion.get position = Some shape :=
  let (tile, listed, picked) := (List.memFilterMap _ (position, shape) pocket.toList).forward agreed
  match u: (found.map (.get tile)).unique with
    | [Some settled] =>
      let pair: (tile, settled) = (position, shape) := Option.someInjective picked
      let tileIs: tile = position := Eq.cong Pair.fst pair
      let shapeIs: settled = shape := Eq.cong Pair.snd pair
      rewrite <- tileIs, <- shapeIs then
        (
          (Set.memToList pocket tile).forward listed,
          List.memMapElim
            (.get tile)
            (Some settled)
            found
            ((List.memUnique (Some settled) _).forward (rewrite u then Inl byComputing)),
          completion member =>
            let there :=
              (List.memUnique (completion.get tile) (found.map (.get tile))).backward
                (List.memMap found completion member _)
            match rewrite u at there then there with
              | Inl same => same.flipped
              | Inr none => Void.impossible none
        )

theorem unionListGet ∀ (known: Map Position Shape) (agreed: List (Position, Shape)) (position: Position) (shape: Shape)
    (got: (known.union agreed.toMap).get position = Some shape):
    known.get position = Some shape ∨ (position, shape) ∈ agreed :=
  let either: (known.get position).orElse (agreed.toMap.get position) = Some shape :=
    rewrite Map.getUnion known position agreed.toMap at got then got
  match k: known.get position with
    | Some before => Inl either
    | None =>
      Inr (Map.lookupLastMem position agreed shape (rewrite Map.getFromList position agreed at either then either))

--| What a round knows is what was known, or a shape every completion of a pocket agrees on.
theorem roundGet ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape) (open: Set Position)
    (position: Position) (shape: Shape)
    (got: (board.settleRound loopTiles known open).get position = Some shape):
    known.get position = Some shape
      ∨ ∃ (pocket: Set Position) (found: List (Map Position Shape)) => pocket ∈ (Graph.fromNeighbours
        (position => directions.filterMap position.step |> .filter (∈ open))
        open.toList).components
        ∧ (board.pocketProblem loopTiles known (chainEnds known) pocket).solutions = Complete found
        ∧ (position, shape) ∈ agreedShapes pocket found :=
  match unionListGet known _ position shape got with
    | Inl before => Inl before
    | Inr listed =>
      let (pocket, inPockets, inAgreed) := (List.memFlatMap _ (position, shape) _).forward listed
      match e: (board.pocketProblem loopTiles known (chainEnds known) pocket).solutions with
        | Complete found => Inr (pocket, found, inPockets, byComputing, inAgreed)

-- The pocket problems

--| A repair cut down to some tiles.
def restrict (shapes: Map Position Shape) (tiles: Set Position): Map Position Shape :=
  shapes.filter (position _ => position ∈ tiles)

theorem restrictGet ∀ (shapes: Map Position Shape) (tiles: Set Position) (position: Position) (shape: Shape)
    (got: (restrict shapes tiles).get position = Some shape):
    shapes.get position = Some shape :=
  let filtered: (shapes.get position).filter (_ => position ∈ tiles) = Some shape :=
    rewrite Map.getFilter shapes position (position _ => position ∈ tiles) at got then got
  match k: shapes.get position with
    | Some value =>
      match c: tiles.contains position with
        | True => filtered

--| A known trace isn't open.
theorem knownMissing ∀ (grid: Grid Tile) (known: Map Position Shape) (position: Position)
    (inside: position ∈ (Board.ofGrid grid).openTiles known):
    known.get position = None :=
  getMissing known position ((openMeans grid known position).forward inside).right

--| Filling in the open tiles from any map that agrees with `known` elsewhere.
theorem unionRestrictGet ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (position: Position):
    (known.union (restrict shapes ((Board.ofGrid grid).openTiles known))).get position
      = (known.get position).orElse
        (if position ∈ (Board.ofGrid grid).openTiles known then shapes.get position else None) :=
  rewrite Map.getUnion known position _, Map.getFilter shapes position _ then
    match c: ((Board.ofGrid grid).openTiles known).contains position with
      | True =>
        (match shapes.get position with
          | Some _ | None => byComputing)
      | False =>
        (match shapes.get position with
          | Some _ | None => byComputing)

--| Every constraint `linksWithin` makes is a link to a neighbour.
theorem linkShape ∀ (inPlay: Position → Bool) (position: Position) (c: Constraint Position Shape)
    (member: c ∈ linksWithin inPlay position):
    ∃ (neighbour: Position) (direction: Direction) => position.step direction = Some neighbour
      ∧ inPlay neighbour = True
      ∧ c = makeConnectivityConstraint position neighbour direction :=
  let link := (direction: Direction) =>
    position.step direction
      |> .filter inPlay
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction)
  let (direction, _, made) := (List.memFilterMap link c [Right, Down]).forward member
  match stepped: position.step direction with
    | Some neighbour =>
      match u: inPlay neighbour with
        | True => (neighbour, direction, byComputing, u, (Option.someInjective made).flipped)

--| A pocket problem's constraints: its links, and `noEarlyLoop`.
theorem pocketConstraint ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (chains: Map LooseEnd ChainEnd) (pocket: Set Position) (c: Constraint Position Shape)
    (member: c ∈ (board.pocketProblem loopTiles known chains pocket).constraints):
    (∃ (position neighbour: Position) (direction: Direction) => position ∈ pocket.toList
      ∧ position.step direction = Some neighbour
      ∧ neighbour ∈ pocket
      ∧ c = makeConnectivityConstraint position neighbour direction)
      ∨ c = noEarlyLoop loopTiles chains pocket :=
  match List.memAppend c
    (pocket.toList.flatMap (linksWithin (∈ pocket)))
    [noEarlyLoop loopTiles chains pocket]
    member with
    | Inl linked =>
      let (position, listed, inLinks) := (List.memFlatMap (linksWithin (∈ pocket)) c _).forward linked
      let (neighbour, direction, step, inPocket, made) := linkShape (∈ pocket) position c inLinks
      Inl (position, neighbour, direction, listed, step, inPocket, made)
    | Inr (Inl same) => Inr same.flipped
    | Inr (Inr none) => Void.impossible none

theorem connectivityLawful ∀ (position neighbour: Position) (direction: Direction):
    (makeConnectivityConstraint position neighbour direction).Lawful :=
  Constraint.linkLawful position neighbour
    (mine theirs => mine.meets theirs direction)
    [Propagator.full]
    (make listed =>
      match listed with
        | Inl same => rewrite <- same then Propagator.fullLawful _ _ _ [Propagator.full]
        | Inr none => Void.impossible none)

--| `noEarlyLoop`'s pruning keeps every completion that closes no loop early, on the stores over the
--| pocket's tiles: a loop it finds through settled tiles is one the completion closes, which is never
--| longer than the board's traces, and a gap both ways reach would close one.
--|
--| Over every store this is false: a store whose variables include settled tiles lets the walk step
--| onto a chain's tiles as well as jump along it, counting them twice. On the board `F--7` / `L--J`,
--| with the loop but (1,0) and (1,2) settled (row, column), the store settled to (1,0) └, (1,2) └,
--| (0,2) ┐, (0,1) ┌, (1,1) ┘ admits that assignment, which closes no loop early (its walks close at
--| 10 tiles, or not at all, and the board has 8 traces), yet the pruning at (1,1) keeps no shape.
theorem earlyLoopLawful ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known) (p: Propagator Position Shape)
    (member: p ∈ (noEarlyLoop (traceTiles grid) (chainEnds known) pocket).propagators):
    p.LawfulOver pocket (noEarlyLoop (traceTiles grid) (chainEnds known) pocket).holds :=
  ?

--| A pocket problem's lawful: its links' `full` propagators, and `noEarlyLoop`'s pruning, keep every
--| completion that closes no loop early.
theorem pocketLawful ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known):
    ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Lawful :=
  c p inConstraints inPropagators =>
    match pocketConstraint (Board.ofGrid grid) (traceTiles grid) known (chainEnds known) pocket c inConstraints with
      | Inl (position, neighbour, direction, _, _, _, made) =>
        let lawful: c.Lawful := rewrite made then connectivityLawful position neighbour direction
        Propagator.lawfulOver p pocket c.holds (lawful p inPropagators)
      | Inr same =>
        rewrite same then
          earlyLoopLawful grid known shapes pocket loop within inOpen p
            (rewrite same at inPropagators then inPropagators)

--| Neighbouring traces of a valid repair meet.
theorem repairMeets ∀ (grid: Grid Tile) (shapes: Map Position Shape) (position neighbour: Position)
    (direction: Direction) (shape other: Shape)
    (valid: ValidRepair grid shapes)
    (found: shapes.get position = Some shape)
    (step: position.step direction = Some neighbour)
    (foundThere: shapes.get neighbour = Some other):
    shape.meets other direction = True :=
  let ((covers, _), joined) := valid
  match repairSide grid shapes covers joined position shape direction found with
    | Inl (met, metShape, stepMet, possible, agrees) =>
      let sameTile: met = neighbour := Option.someInjective (Eq.trans stepMet.flipped step)
      let sameShape: metShape = other :=
        Option.someInjective
          (Eq.trans (repairPossibleGet shapes met metShape possible).flipped (rewrite sameTile then foundThere))
      (meetsIff shape other direction).backward (rewrite <- sameShape then agrees)
    | Inr (_, noTrace) =>
      Void.impossible
        (noTrace neighbour step ((covers neighbour).forward (Map.containsOfGet shapes neighbour other foundThere)))

theorem restrictInside ∀ (shapes: Map Position Shape) (tiles: Set Position) (position: Position)
    (inside: position ∈ tiles):
    (restrict shapes tiles).get position = shapes.get position :=
  rewrite Map.getFilter shapes position (position _ => position ∈ tiles), inside then
    (match shapes.get position with | Some _ | None => byComputing)

theorem restrictOutside ∀ (shapes: Map Position Shape) (tiles: Set Position) (position: Position)
    (outside: position ∉ tiles):
    (restrict shapes tiles).get position = None :=
  match c: tiles.contains position with
    | True => Void.impossible (outside c)
    | False =>
      rewrite Map.getFilter shapes position (position _ => position ∈ tiles), c then
        (match shapes.get position with
          | Some _ | None => byComputing)

-- Following trails

theorem loopLongerBy ∀ (trail: Trail) (by length: Nat)
    (longer: Some (trail.longer by) = Some (Loop length)):
    ∃ (inner: Nat) => trail = Loop inner ∧ length = inner + by :=
  match trail with | Loop inner => (inner, byComputing, cases)

--| A walk that steps back onto its start closes there, at length one.
theorem followClose ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (length: Nat)
    (stepped: at.step leaving = Some start)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    length = 1 :=
  rewrite follow.unfold, stepped, DecEq.refl start at closes then
    match startShape: shapeAt start with
      | Some startsAs =>
        match backs: startsAs.connects leaving.opposite with
          | True => cases

theorem followCloseShape ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (length: Nat)
    (stepped: at.step leaving = Some start)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    ∃ (startsAs: Shape) => shapeAt start = Some startsAs ∧ startsAs.connects leaving.opposite = True :=
  rewrite follow.unfold, stepped, DecEq.refl start at closes then
    match startShape: shapeAt start with
      | Some startsAs =>
        match backs: startsAs.connects leaving.opposite with
          | True => (startsAs, byComputing, byComputing)

theorem followCloseBack ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (startsAs: Shape)
    (stepped: at.step leaving = Some start)
    (startShape: shapeAt start = Some startsAs)
    (backs: startsAs.connects leaving.opposite = True):
    follow shapeAt chains start at leaving unvisited = Some (Loop 1) :=
  rewrite follow.unfold, stepped, DecEq.refl start, startShape, backs

--| A walk that reaches a loose end jumps along its chain, counting the chain's tiles.
theorem followJump ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (far: ChainEnd) (length: Nat)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (jump: chains.get { tile = next, towards = leaving.opposite } = Some far)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    next ∈ unvisited
      ∧ ∃ (inner: Nat) => follow shapeAt chains start far.tile far.towards (unvisited.remove next) = Some (Loop inner)
        ∧ length = inner + far.length :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, jump at closes then
    match present: unvisited.contains next with
      | True =>
        match rest: follow shapeAt chains start far.tile far.towards (unvisited.remove next) with
          | Some trail =>
            let (inner, isLoop, longer) := loopLongerBy trail far.length length closes
            (present, inner, rewrite <- isLoop then byComputing, longer)

theorem followJumpBack ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (far: ChainEnd) (inner: Nat)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (jump: chains.get { tile = next, towards = leaving.opposite } = Some far)
    (present: next ∈ unvisited)
    (rest: follow shapeAt chains start far.tile far.towards (unvisited.remove next) = Some (Loop inner)):
    follow shapeAt chains start at leaving unvisited = Some (Loop (inner + far.length)) :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, jump, present, rest

--| A walk that reaches a tile with no loose end there passes through the tile.
theorem followTile ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (shape: Shape) (length: Nat)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (found: shapeAt next = Some shape)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    next ∈ unvisited
      ∧ ∃ (onward: Direction) (inner: Nat) => shape.otherEnd leaving.opposite = Some onward
        ∧ follow shapeAt chains start next onward (unvisited.remove next) = Some (Loop inner)
        ∧ length = inner + 1 :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, found at closes then
    match present: unvisited.contains next with
      | True =>
        match ends: shape.otherEnd leaving.opposite with
          | Some onward =>
            match rest: follow shapeAt chains start next onward (unvisited.remove next) with
              | Some trail =>
                let (inner, isLoop, longer) := loopLongerBy trail 1 length closes
                (present, onward, inner, ends, rewrite <- isLoop then byComputing, longer)

theorem followTileBack ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving onward: Direction) (unvisited: Set Position) (shape: Shape) (inner: Nat)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (found: shapeAt next = Some shape)
    (present: next ∈ unvisited)
    (ends: shape.otherEnd leaving.opposite = Some onward)
    (rest: follow shapeAt chains start next onward (unvisited.remove next) = Some (Loop inner)):
    follow shapeAt chains start at leaving unvisited = Some (Loop (inner + 1)) :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, found, present, ends, rest

--| A walk that reaches a tile with no shape and no loose end stops open there.
theorem followGap ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (length: Nat)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (missing: shapeAt next = None)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    Void :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, missing at closes then cases

--| A chain recorded for a loose end starts at a settled tile, through its other end.
theorem chainLookup ∀ (known: Map Position Shape) (tile: Position) (towards: Direction) (far: ChainEnd)
    (found: (chainEnds known).get { tile, towards } = Some far):
    ∃ (shape: Shape) (other: Direction) => known.get tile = Some shape
      ∧ shape.otherEnd towards = Some other
      ∧ farEnd known tile other (known.keySet.remove tile) = Some far :=
  let listed := Map.getFromListMem _ { tile, towards } far found
  let ((position, shape), entry, inLoose) := (List.memFlatMap _ ({ tile, towards }, far) known.toList).forward listed
  let loose := (direction: Direction) =>
    if (connectedNext known position direction).isSome then None
    else
      (shape.otherEnd direction).flatMap (other =>
        (farEnd known position other (known.keySet.remove position)).map (end =>
          ({ tile = position, towards = direction }, end)))
  let (direction, _, made) := (List.memFilterMap loose ({ tile, towards }, far) shape.ends.toList).forward inLoose
  let got := (Map.memToList known position shape).forward entry
  match c: (connectedNext known position direction).isSome with
    | False =>
      match o: shape.otherEnd direction with
        | Some other =>
          match e: farEnd known position other (known.keySet.remove position) with
            | Some end =>
              let same := Option.someInjective made
              let sameTile: position = tile := Eq.cong (.fst.tile) same
              let sameTowards: direction = towards := Eq.cong (.fst.towards) same
              let sameEnd: end = far := Eq.cong (.snd) same
              rewrite <- sameTile, <- sameTowards, <- sameEnd then (shape, other, got, o, e)

theorem connectedNextSome ∀ (known: Map Position Shape) (at next: Position) (leaving: Direction) (shape: Shape)
    (connected: connectedNext known at leaving = Some (next, shape)):
    at.step leaving = Some next ∧ known.get next = Some shape ∧ shape.connects leaving.opposite = True :=
  match stepped: at.step leaving with
    | Some stepTo =>
      match got: known.get stepTo with
        | Some there =>
          match backs: there.connects leaving.opposite with
            | True =>
              let same := Option.someInjective connected
              let sameTile: stepTo = next := Eq.cong (.fst) same
              let sameShape: there = shape := Eq.cong (.snd) same
              rewrite <- sameTile, <- sameShape then (byComputing, got, backs)

theorem connectsEnds ∀ (shape: Shape) (direction: Direction)
    (connects: Connects shape direction):
    direction ∈ shape.ends.toList :=
  cases shape then match connects with
    | Inl same => rewrite same then Inl byComputing
    | Inr same => rewrite same then Inr (Inl byComputing)

--| A settled tile's end that no settled neighbour connects to, with a chain beyond, is recorded.
theorem chainPresent ∀ (known: Map Position Shape) (tile: Position) (towards other: Direction)
    (shape: Shape) (far: ChainEnd)
    (got: known.get tile = Some shape)
    (connects: Connects shape towards)
    (loose: connectedNext known tile towards = None)
    (ends: shape.otherEnd towards = Some other)
    (chain: farEnd known tile other (known.keySet.remove tile) = Some far):
    (chainEnds known).get { tile, towards } = Some far :=
  let endOf := (direction: Direction) =>
    if (connectedNext known tile direction).isSome then None
    else
      (shape.otherEnd direction).flatMap (other =>
        (farEnd known tile other (known.keySet.remove tile)).map (end => ({ tile, towards = direction }, end)))
  let made: endOf towards = Some ({ tile, towards }, far) := rewrite loose, ends, chain
  let inLoose: ({ tile, towards }, far) ∈ shape.ends.toList.filterMap endOf :=
    (List.memFilterMap endOf ({ tile, towards }, far) shape.ends.toList).backward (
      towards,
      connectsEnds shape towards connects,
      made
    )
  let listed: ({ tile, towards }, far) ∈ known.flatMapToList (chainEnds.looseEnds known) :=
    (List.memFlatMap _ ({ tile, towards }, far) known.toList).backward (
      (tile, shape),
      (Map.memToList known tile shape).backward got,
      inLoose
    )
  let (found, last) := Map.lookupLastSome { tile, towards } _ far listed
  let lookedUp: (chainEnds known).get { tile, towards } = Some found :=
    Eq.trans (Map.getFromList { tile, towards } _) last
  let (shape2, other2, got2, ends2, chain2) := chainLookup known tile towards found lookedUp
  let sameShape: shape2 = shape := Option.someInjective (Eq.trans got2.flipped got)
  let sameOther: other2 = other := Option.someInjective (Eq.trans (rewrite sameShape at ends2 then ends2).flipped ends)
  let sameFar: found = far := Option.someInjective (Eq.trans (rewrite sameOther at chain2 then chain2).flipped chain)
  rewrite <- sameFar then lookedUp

--| A walk with no chains through a chain of settled tiles, the walk's own, comes out at the chain's far
--| end, having counted the chain's tiles.
theorem chainPlain ∀ (shapes known: Map Position Shape) (start at: Position) (leaving: Direction)
    (visit unvisited: Set Position) (far: ChainEnd) (length: Nat)
    (within: Within known shapes)
    (startOut: known.get start = None)
    (chain: farEnd known at leaving visit = Some far)
    (plain: follow shapes.get Map.empty start at leaving unvisited = Some (Loop length)):
    ∃ (later: Set Position) (inner: Nat) => follow shapes.get Map.empty start far.tile far.towards later
      = Some (Loop inner)
      ∧ length + 1 = inner + far.length
    decreasing visit.size
:=
  rewrite farEnd.unfold at chain then
    match c: connectedNext known at leaving with
      | None =>
        let same := Option.someInjective chain
        rewrite <- same then (unvisited, length, plain, byComputing)
      | Some (next, shape) =>
        match present: visit.contains next with
          | True =>
            match o: shape.otherEnd leaving.opposite with
              | Some onward =>
                match r: farEnd known next onward (visit.remove next) with
                  | Some end =>
                    let same := Option.someInjective chain
                    let (stepped, got, _) := connectedNextSome known at next leaving shape c
                    let notStart: next ≠ start := isStart =>
                      Option.noneNotSome shape (Eq.trans (rewrite <- isStart at startOut then startOut).flipped got)
                    let (_, onward2, innerLength, ends, rest, counted) :=
                      followTile shapes.get Map.empty start at next leaving unvisited shape length stepped notStart
                          byComputing
                          (within next shape got)
                          plain
                    let sameOnward: onward2 = onward := Option.someInjective (Eq.trans ends.flipped o)
                    let (later, n, plainFar, farCounted) :=
                      chainPlain shapes known start next onward
                        (visit.remove next)
                        (unvisited.remove next)
                        end
                        innerLength
                        within
                        startOut
                        r
                        (rewrite <- sameOnward then rest)
                        [decreasing := Set.removeSmaller visit next present]
                    rewrite <- same then (later, n, plainFar, arithmetic)

theorem followNoStep ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (length: Nat)
    (stepped: at.step leaving = None)
    (closes: follow shapeAt chains start at leaving unvisited = Some (Loop length)):
    Void :=
  rewrite follow.unfold, stepped at closes then cases

theorem removeKeeps ∀ (s t: Set Position) (key position: Position)
    (keeps: position ∈ s → position ∈ t)
    (held: position ∈ s.remove key):
    position ∈ t.remove key :=
  match DecEq.split position key with
    | Inl same => Void.impossible (notInRemove s key (rewrite same at held then held))
    | Inr other =>
      rewrite Set.containsRemoveOther t key position other then
        keeps (rewrite Set.containsRemoveOther s key position other at held then held)

--| A walk with no chains that closes, stepping into a chain of settled tiles, walks the chain to its
--| far end: so `farEnd` finds that end, whose last step leads off the settled tiles, and the walk
--| goes on from there. `farEnd`'s own unvisited set may hold more than the walk's.
theorem plainFarEnd ∀ (shapes known: Map Position Shape) (start at: Position) (leaving: Direction)
    (visit unvisited: Set Position) (length: Nat)
    (within: Within known shapes)
    (startOut: known.get start = None)
    (inVisit: ∀ (position: Position) (shape: Shape) => known.get position = Some shape
      → position ∈ unvisited
      → position ∈ visit)
    (plain: follow shapes.get Map.empty start at leaving unvisited = Some (Loop length)):
    ∃ (far: ChainEnd) (later: Set Position) (inner: Nat) => farEnd known at leaving visit = Some far
      ∧ connectedNext known far.tile far.towards = None
      ∧ follow shapes.get Map.empty start far.tile far.towards later = Some (Loop inner)
      ∧ later ⊆ unvisited
      ∧ inner ≤ length
      ∧ length + 1 = inner + far.length
    decreasing visit.size
:=
  rewrite farEnd.unfold then
    match c: connectedNext known at leaving with
      | None => (
        { tile = at, towards = leaving, length = 1 },
        unvisited,
        length,
        byComputing,
        c,
        plain,
        (_ held => held),
        arithmetic,
        arithmetic
      )
      | Some (next, shape) =>
        let (stepped, got, _) := connectedNextSome known at next leaving shape c
        let notStart: next ≠ start := isStart =>
          Option.noneNotSome shape (Eq.trans (rewrite <- isStart at startOut then startOut).flipped got)
        let (presentU, onward, innerLength, ends, rest, counted) :=
          followTile shapes.get Map.empty start at next leaving unvisited shape length stepped notStart byComputing
            (within next shape got)
            plain
        let presentV := inVisit next shape got presentU
        rewrite presentV, ends then
          let (far, later, n, farOk, loose, plainFar, sub, shorter, farCounted) :=
            plainFarEnd shapes known start next onward
              (visit.remove next)
              (unvisited.remove next)
              innerLength
              within
              startOut
              (position other found held =>
                removeKeeps unvisited visit next position (inVisit position other found) held)
              rest
              [decreasing := Set.removeSmaller visit next presentV]
          rewrite farOk then
            (
              { far | length = far.length + 1 },
              later,
              n,
              byComputing,
              loose,
              plainFar,
              (position held => Set.containsOfRemove unvisited next position (sub position held)),
              arithmetic,
              arithmetic
            )

--| A walk through a completion that jumps along the chains of settled tiles, and one with no chains
--| through a repair holding both, close at the same length: each jump counts the tiles the plain walk
--| passes. By induction on the chained walk, as `follow` recurs: a tile with no loose end is a step of
--| both (`followTile`), and a jump is a step into the chain's first tile and then the walk along it
--| (`chainLookup`, `chainPlain`).
theorem chainedPlain ∀ (shapes known completion: Map Position Shape) (start at: Position) (leaving: Direction)
    (unvisited visit: Set Position) (length plainLength: Nat)
    (within: Within known shapes)
    (completionWithin: Within completion shapes)
    (startOut: known.get start = None)
    (chained: follow completion.get (chainEnds known) start at leaving unvisited = Some (Loop length))
    (plain: follow shapes.get Map.empty start at leaving visit = Some (Loop plainLength)):
    length = plainLength
    decreasing unvisited.size
:=
  match stepped: at.step leaving with
    | None =>
      Void.impossible (followNoStep completion.get (chainEnds known) start at leaving unvisited length stepped chained)
    | Some next =>
      match isStart: next == start with
        | True =>
          let same: next = start := DecEq.sound isStart
          let toStart: at.step leaving = Some start := rewrite <- same then stepped
          Eq.trans
            (followClose completion.get (chainEnds known) start at leaving unvisited length toStart chained)
            (followClose shapes.get Map.empty start at leaving visit plainLength toStart plain).flipped
        | False =>
          let notStart: next ≠ start := DecEq.soundFalse next start isStart
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, counted) :=
                followJump completion.get
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far
                  length
                  stepped
                  notStart
                  jump
                  chained
              let (shape, other, got, ends, chain) := chainLookup known next leaving.opposite far jump
              let (_, onward, plainInner, plainEnds, plainRest, plainCounted) :=
                followTile shapes.get Map.empty start at next leaving visit shape plainLength stepped notStart
                    byComputing
                    (within next shape got)
                    plain
              let sameOnward: onward = other := Option.someInjective (Eq.trans plainEnds.flipped ends)
              let (later, n, plainFar, farCounted) :=
                chainPlain shapes known start next other
                  (known.keySet.remove next)
                  (visit.remove next)
                  far
                  plainInner
                  within
                  startOut
                  chain
                  (rewrite <- sameOnward then plainRest)
              let same :=
                chainedPlain shapes known completion start far.tile far.towards
                  (unvisited.remove next)
                  later
                  inner
                  n
                  within
                  completionWithin
                  startOut
                  rest
                  plainFar
                  [decreasing := Set.removeSmaller unvisited next present]
              arithmetic
            | None =>
              match found: completion.get next with
                | None =>
                  Void.impossible
                    (followGap completion.get
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      length
                      stepped
                      notStart
                      jump
                      found
                      chained)
                | Some shape =>
                  let (present, onward, inner, ends, rest, counted) :=
                    followTile completion.get
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape
                      length
                      stepped
                      notStart
                      jump
                      found
                      chained
                  let (_, onward2, plainInner, plainEnds, plainRest, plainCounted) :=
                    followTile shapes.get Map.empty start at next leaving visit shape plainLength stepped notStart
                        byComputing
                        (completionWithin next shape found)
                        plain
                  let sameOnward: onward2 = onward := Option.someInjective (Eq.trans plainEnds.flipped ends)
                  let same :=
                    chainedPlain shapes known completion start next onward
                      (unvisited.remove next)
                      (visit.remove next)
                      inner
                      plainInner
                      within
                      completionWithin
                      startOut
                      rest
                      (rewrite <- sameOnward then plainRest)
                      [decreasing := Set.removeSmaller unvisited next present]
                  arithmetic

--| Round a single loop, the walk with no chains from any trace closes after passing every trace. As
--| `isSingleLoopComplete`, from any trace instead of the least: the walk closes (`followCloses`), and
--| what it leaves unvisited is the start alone, since the start reaches every trace and the walk's
--| tiles link only to each other (`followLoop`).
theorem loopFromAny ∀ (shapes: Map Position Shape) (start: Position) (startsAs: Shape)
    (joined: Joined shapes)
    (connected: ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b)
    (found: shapes.get start = Some startsAs):
    follow shapes.get Map.empty start start startsAs.ends.one shapes.keySet = Some (Loop shapes.size) :=
  let startHeld := Map.containsOfGet shapes start startsAs found
  let outOfKeys: ∀ (other ∈ shapes) => other ∉ shapes.keySet → Void := other otherHeld missing =>
    missing (inKeySet shapes other otherHeld)
  let (length, closes) :=
    followCloses shapes start start startsAs.ends.one shapes.keySet startsAs joined found
      (endsOneConnects startsAs)
      (Inl byComputing)
      (other next otherHeld missing _ => (outOfKeys other otherHeld missing).impossible)
      (other otherHeld missing _ => (outOfKeys other otherHeld missing).impossible)
  let (rest, walked) :=
    followLoop shapes start start startsAs.ends.one shapes.keySet length startsAs found
      (endsOneConnects startsAs)
      (Inl byComputing)
      closes
  let (closer, startsAs2, closing) := walked.closing
  let sameShape: startsAs2 = startsAs := Option.someInjective (Eq.trans closing.found.flipped found)
  let startLeft: start ∈ rest := match left: rest.contains start with
    | True => left
    | False =>
      ((walked.visited start (inKeySet shapes start startHeld) (missingOf rest _ left)).notStart byComputing).impossible
  let keeps: ∀ (from to: Position) => Linked shapes from to
    → from ∈ shapes ∧ (from ∉ rest ∨ from = start)
    → to ∈ shapes ∧ (to ∉ rest ∨ to = start) :=
    from to link (fromHeld, fromOut) =>
      (
        linkedHeld shapes from to link,
        match fromOut with
          | Inl fromMissing => (walked.visited from (inKeySet shapes from fromHeld) fromMissing).linksOut to link
          | Inr fromStart =>
            let (direction, shape, step, got, towards, _) := link
            let isStartsAs: shape = startsAs :=
              Option.someInjective (Eq.trans got.flipped (rewrite fromStart then found))
            match twoEnds startsAs startsAs.ends.one closer direction
              (endsOneConnects startsAs)
              (rewrite <- sameShape then closing.connects)
              (same => closing.turns byComputing same.flipped)
              (rewrite <- isStartsAs then towards) with
              | Inl isOne => walked.onward to (rewrite <- isOne, <- fromStart then step)
              | Inr isCloser =>
                match closing.closedBy to (rewrite <- isCloser, <- fromStart then step) with
                  | Inl (isStart, _) => Inr isStart
                  | Inr (_, missing) => Inl missing
      )
  let onlyStart: ∀ (other ∈ rest) => other = start := other left =>
    let otherHeld := heldOfKeySet shapes other (walked.within other left)
    let (_, otherOut) :=
      Relation.reachesKeeps
        (Linked shapes)
        (to => to ∈ shapes ∧ (to ∉ rest ∨ to = start))
        keeps
        (connected start other startHeld otherHeld)
        (startHeld, Inr byComputing)
    match otherOut with
      | Inl missing => (missing left).impossible
      | Inr isStart => isStart
  let one := sizeOne rest start startLeft onlyStart
  let sized: length = shapes.size := arithmetic [walked.counted, keySetSize shapes]
  rewrite sized at closes then closes

--| The converse of `chainedPlain`, for a repair made of the settled tiles and a completion: a walk with
--| no chains through it that closes is matched by the chained walk through the completion, which
--| closes at the same length. The chained walk's unvisited set may hold more than the plain walk's.
--| By induction on the plain walk's length: a step onto a completed tile is a step of both, and a
--| step onto a settled tile is onto a loose end, whose chain the plain walk then follows to its far
--| end (`plainFarEnd`, `chainPresent`); where the walk stands, its way on leads off the settled tiles.
theorem plainChained ∀ (merged known completion: Map Position Shape) (start at: Position) (leaving: Direction)
    (unvisited visit: Set Position) (length: Nat)
    (knownIn: Within known merged)
    (completionIn: Within completion merged)
    (split: ∀ (position: Position) (shape: Shape) => merged.get position = Some shape
      → known.get position = Some shape ∨ completion.get position = Some shape)
    (startOut: known.get start = None)
    (loose: connectedNext known at leaving = None ∨ known.get at = None)
    (sub: visit ⊆ unvisited)
    (plain: follow merged.get Map.empty start at leaving visit = Some (Loop length)):
    follow completion.get (chainEnds known) start at leaving unvisited = Some (Loop length)
    decreasing length
:=
  match stepped: at.step leaving with
    | None => Void.impossible (followNoStep merged.get Map.empty start at leaving visit length stepped plain)
    | Some next =>
      match isStart: next == start with
        | True =>
          let same: next = start := DecEq.sound isStart
          let toStart: at.step leaving = Some start := rewrite <- same then stepped
          let one := followClose merged.get Map.empty start at leaving visit length toStart plain
          let (startsAs, got, backs) :=
            followCloseShape merged.get Map.empty start at leaving visit length toStart plain
          let completed: completion.get start = Some startsAs := match split start startsAs got with
            | Inl settled => Void.impossible (Option.noneNotSome startsAs (Eq.trans startOut.flipped settled))
            | Inr completed => completed
          rewrite one then
            followCloseBack completion.get (chainEnds known) start at leaving unvisited startsAs toStart completed backs
        | False =>
          let notStart: next ≠ start := DecEq.soundFalse next start isStart
          match k: known.get next with
            | Some shape =>
              let (presentV, onward, inner, ends, rest, counted) :=
                followTile merged.get Map.empty start at next leaving visit shape length stepped notStart byComputing
                  (knownIn next shape k)
                  plain
              let (connectsBack, _, _) := (otherEndSome shape leaving.opposite onward).forward ends
              let backs := (connectsMeans shape leaving.opposite).backward connectsBack
              let back: next.step leaving.opposite = Some at := stepOpposite at leaving next stepped
              let looseNext: connectedNext known next leaving.opposite = None := match loose with
                | Inr atOut => rewrite back, atOut
                | Inl atLoose =>
                  Void.impossible (Option.someNotNone (next, shape) (rewrite backs at atLoose then atLoose))
              let (far, later, n, farOk, farLoose, plainFar, laterSub, shorter, farCounted) :=
                plainFarEnd merged known start next onward
                  (known.keySet.remove next)
                  (visit.remove next)
                  inner
                  knownIn
                  startOut
                  (position other found held =>
                    removeKeeps visit known.keySet next position
                      (_ => inKeySet known position (Map.containsOfGet known position other found))
                      held)
                  rest
              let key := chainPresent known next leaving.opposite onward shape far k connectsBack looseNext ends farOk
              let jumped :=
                plainChained merged known completion start far.tile far.towards
                  (unvisited.remove next)
                  later
                  n
                  knownIn
                  completionIn
                  split
                  startOut
                  (Inl farLoose)
                  (position held => removeKeeps visit unvisited next position (sub position) (laterSub position held))
                  plainFar
              let whole :=
                followJumpBack completion.get
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far
                  n
                  stepped
                  notStart
                  key
                  (sub next presentV)
                  jumped
              let sameLength: n + far.length = length := arithmetic
              rewrite <- sameLength then whole
            | None =>
              let noJump: (chainEnds known).get { tile = next, towards = leaving.opposite } = None :=
                match j: (chainEnds known).get { tile = next, towards = leaving.opposite } with
                  | None => byComputing
                  | Some far =>
                    let (other, _, settled, _, _) := chainLookup known next leaving.opposite far j
                    Void.impossible (Option.noneNotSome other (Eq.trans k.flipped settled))
              match m: merged.get next with
                | None =>
                  Void.impossible
                    (followGap merged.get Map.empty start at next leaving visit length stepped notStart byComputing m
                        plain)
                | Some shape =>
                  let completed: completion.get next = Some shape := match split next shape m with
                    | Inl settled => Void.impossible (Option.noneNotSome shape (Eq.trans k.flipped settled))
                    | Inr completed => completed
                  let (presentV, onward, inner, ends, rest, counted) :=
                    followTile merged.get Map.empty start at next leaving visit shape length stepped notStart
                        byComputing m plain
                  let stepped2 :=
                    plainChained merged known completion start next onward
                      (unvisited.remove next)
                      (visit.remove next)
                      inner
                      knownIn
                      completionIn
                      split
                      startOut
                      (Inr k)
                      (position held => removeKeeps visit unvisited next position (sub position) held)
                      rest
                  rewrite counted then
                    followTileBack completion.get
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      onward
                      unvisited
                      shape
                      inner
                      stepped
                      notStart
                      noJump
                      completed
                      (sub next presentV)
                      ends
                      stepped2

--| No completion that a single-loop repair gives a pocket closes a loop shorter than every trace:
--| a loop through it is the repair's own, which passes every trace.
theorem loopNotEarly ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known):
    closesEarly (traceTiles grid) (chainEnds known) (restrict shapes pocket) = False :=
  let (((covers, _), joined), _, connected) := loop
  let completion := restrict shapes pocket
  let tiles: traceTiles grid = shapes.keySet := Set.extIff (traceTiles grid) shapes.keySet (position =>
    {
      forward = listed =>
        inKeySet shapes position ((covers position).backward ((variablesIff grid position).forward listed)),
      backward = keyed =>
        (variablesIff grid position).backward ((covers position).forward (heldOfKeySet shapes position keyed))
    })
  rewrite Map.anyToList then
    (List.anyReadsFalse _ _).backward ((start, shape) member =>
      let got := (Map.memToList completion start shape).forward member
      let inPocket: start ∈ pocket := match c: pocket.contains start with
        | True => c
        | False =>
          Void.impossible
            (Option.noneNotSome shape
              (Eq.trans (restrictOutside shapes pocket start (missingOf pocket start c)).flipped got))
      let startOut := knownMissing grid known start (inOpen start inPocket)
      let plain := loopFromAny shapes start shape joined connected (restrictGet shapes pocket start shape got)
      match r: follow completion.get (chainEnds known) start start shape.ends.one (traceTiles grid) with
        | None => byComputing
        | Some (OpenAt _ _ _) => byComputing
        | Some (Loop length) =>
          let same :=
            chainedPlain shapes known completion start start shape.ends.one
              (traceTiles grid)
              shapes.keySet
              length
              shapes.size
              within
              (restrictGet shapes pocket)
              startOut
              r
              plain
          match lt: length < (traceTiles grid).size with
            | False => byComputing
            | True =>
              Void.impossible (Nat.lessIrrefl shapes.size (rewrite same, tiles, keySetSize shapes at lt then lt)))

--| A single-loop repair's shape on an open tile meets every known neighbour, and is a candidate.
theorem loopFits ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (position: Position) (shape: Shape)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (found: shapes.get position = Some shape):
    shape ∈ (Board.ofGrid grid).getCandidateShapes position
      ∧ directions.all (direction =>
        position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction))
        = True :=
  let valid := loop.left
  let ((covers, keeps), joined) := valid
  let meetsAll := (direction: Direction) =>
    position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction)
  (
    (candidateIff grid position shape).backward (
      own traced => Option.someInjective (Eq.trans found.flipped (keeps position own traced)),
      direction connects =>
        let (neighbour, other, step, got, _) := (joined position shape direction found).forward connects
        (neighbour, step, (covers neighbour).forward (Map.containsOfGet shapes neighbour other got))
    ),
    (List.allReads directions meetsAll).backward (direction _ =>
      match step: position.step direction with
        | None => byComputing
        | Some neighbour =>
          match there: known.get neighbour with
            | None => byComputing
            | Some other =>
              repairMeets grid shapes position neighbour direction shape other valid found step
                (within neighbour other there))
  )

--| A single-loop repair, cut down to a pocket of open tiles, completes the pocket.
theorem loopSolvesPocket ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known):
    ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution
      (restrict shapes pocket) :=
  let board := Board.ofGrid grid
  let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) pocket
  let valid := loop.left
  let ((covers, _), _) := valid
  let cut := restrict shapes pocket
  let shapeAt := (position: Position) (inside: position ∈ pocket) =>
    Map.getOfContains shapes position
      ((covers position).backward ((openMeans grid known position).forward (inOpen position inside)).left)
  (
    position inside =>
      let (shape, found) := shapeAt position inside
      let (candidate, fits) := loopFits grid known shapes position shape loop within found
      let fitsAll := (shape: Shape) =>
        directions.all (direction =>
          position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction))
      (
        shape,
        (rewrite restrictInside shapes pocket position inside, found),
        all reads =>
          let same: (board.getCandidateShapes position).filter fitsAll = all :=
            amongInjective
              (Eq.trans
                (byComputing: problem.values position
                  = Among ((board.getCandidateShapes position).filter fitsAll)).flipped
                reads)
          rewrite <- same then
            (Set.containsFilterIff (board.getCandidateShapes position) shape fitsAll).backward (candidate, fits)
      ),
    position outside => restrictOutside shapes pocket position outside,
    c member =>
      match pocketConstraint board (traceTiles grid) known (chainEnds known) pocket c member with
        | Inl (position, neighbour, direction, listed, step, inPocket, made) =>
          let inside := (Set.memToList pocket position).forward listed
          let (shape, found) := shapeAt position inside
          let (other, foundThere) := shapeAt neighbour inPocket
          rewrite made,
              restrictInside shapes pocket position inside,
              restrictInside shapes pocket neighbour inPocket,
              found,
              foundThere then
            repairMeets grid shapes position neighbour direction shape other valid found step foundThere
        | Inr same =>
          let early := loopNotEarly grid known shapes pocket loop within inOpen
          rewrite same then (rewrite early: (!closesEarly (traceTiles grid) (chainEnds known) cut) = True)
  )

--| A tile a pocket's completion gives a shape is in the pocket.
theorem completionWithin ∀ (grid: Grid Tile) (known completion: Map Position Shape) (pocket: Set Position)
    (position: Position)
    (solution: ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution completion)
    (held: position ∈ completion):
    position ∈ pocket :=
  let (_, outside, _) := solution
  if inside: position ∈ pocket then inside
  else
    let (shape, got) := Map.getOfContains completion position held
    Void.impossible (Option.noneNotSome shape (Eq.trans (outside position inside).flipped got))

--| A completion gives each tile one of the shapes it starts with.
theorem completionCandidate ∀ (grid: Grid Tile) (known completion: Map Position Shape) (pocket: Set Position)
    (position: Position) (shape: Shape)
    (solution: ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution completion)
    (got: completion.get position = Some shape):
    shape ∈ (Board.ofGrid grid).getCandidateShapes position :=
  let board := Board.ofGrid grid
  let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) pocket
  let inside :=
    completionWithin grid known completion pocket position solution (Map.containsOfGet completion position shape got)
  let (value, gotValue, declared) := solution.left position inside
  let same: value = shape := Option.someInjective (Eq.trans gotValue.flipped got)
  let fits := (shape: Shape) =>
    directions.all (direction =>
      position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction))
  let reads: problem.values position = Among ((board.getCandidateShapes position).filter fits) := byComputing
  let member := declared _ reads
  rewrite <- same then ((Set.containsFilterIff (board.getCandidateShapes position) value fits).forward member).left

theorem candidateKept ∀ (grid: Grid Tile) (position: Position) (shape own: Shape)
    (candidate: shape ∈ (Board.ofGrid grid).getCandidateShapes position)
    (traced: grid.at position = Some (Trace own)):
    shape = own :=
  ((candidateIff grid position shape).forward candidate).left own traced

--| A round keeps what is known settled: what a pocket's completions agree on is a shape it starts
--| with, and every single-loop repair cut down to the pocket is one of them.
theorem roundSettled ∀ (grid: Grid Tile) (known: Map Position Shape)
    (settled: Settled grid known):
    Settled grid ((Board.ofGrid grid).settleRound (traceTiles grid) known ((Board.ofGrid grid).openTiles known)) :=
  let board := Board.ofGrid grid
  let open := board.openTiles known
  let next := board.settleRound (traceTiles grid) known open
  let inOpen :=
    (pocket: Set Position)
        (inPockets: pocket ∈ (Graph.fromNeighbours
          (position => directions.filterMap position.step |> .filter (∈ open))
          open.toList).components) (position: Position) (inside: position ∈ pocket) =>
      pocketWithin open pocket position inPockets inside
  {
    held = position member =>
      let (shape, got) := Map.getOfContains next position member
      match roundGet board (traceTiles grid) known open position shape got with
        | Inl before => settled.held position (Map.containsOfGet known position shape before)
        | Inr (pocket, found, inPockets, solved, agreed) =>
          let inside := (agreedMem pocket found position shape agreed).left
          ((openMeans grid known position).forward (inOpen pocket inPockets position inside)).left,
    kept = position shape own got traced =>
      match roundGet board (traceTiles grid) known open position shape got with
        | Inl before => settled.kept position shape own before traced
        | Inr (pocket, found, inPockets, solved, agreed) =>
          let (_, (completion, member, gotThere), _) := agreedMem pocket found position shape agreed
          let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) pocket
          let solution := ConstraintProblem.searchFromSound problem None completion (rewrite solved then member)
          candidateKept grid position shape own
            (completionCandidate grid known completion pocket position shape solution gotThere)
            traced,
    inEveryLoop = other loop position shape got =>
      match roundGet board (traceTiles grid) known open position shape got with
        | Inl before => settled.inEveryLoop other loop position shape before
        | Inr (pocket, found, inPockets, solved, agreed) =>
          let (_, _, all) := agreedMem pocket found position shape agreed
          let within := settled.inEveryLoop other loop
          let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) pocket
          let cut := restrict other pocket
          let member :=
            ConstraintProblem.solutionsComplete problem found cut
              (pocketLawful grid known other pocket loop within (inOpen pocket inPockets))
              solved
              (loopSolvesPocket grid known other pocket loop within (inOpen pocket inPockets))
          restrictGet other pocket position shape (all cut member)
  }

theorem ifLess ∀ (m n: Nat)
    (less: m < n) (x y: () → {Fail} b):
    Fail.toResult (() => if m < n then x () else y ()) = Fail.toResult x :=
  match e: m < n with | True => byComputing

theorem ifNotLess ∀ (m n: Nat)
    (more: ¬(m < n)) (x y: () → {Fail} b):
    Fail.toResult (() => if m < n then x () else y ()) = Fail.toResult y :=
  match e: m < n with
    | True => Void.impossible (more e)
    | False => byComputing

theorem settleEmpty ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = True):
    Fail.toResult (() => board.settlePockets loopTiles known) = Ok known :=
  rewrite Board.settlePockets.unfold board loopTiles known, empty

theorem settleProgress ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = False)
    (less: (board.openTiles (board.settleRound loopTiles known (board.openTiles known))).size
      < (board.openTiles known).size):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() =>
        board.settlePockets loopTiles (board.settleRound loopTiles known (board.openTiles known))) :=
  let settled := board.settleRound loopTiles known (board.openTiles known)
  rewrite Board.settlePockets.unfold board loopTiles known, empty then
    ifLess _ _ less (() => board.settlePockets loopTiles settled) (() =>
      board.searchRest loopTiles known (chainEnds known) (board.openTiles known))

theorem settleStuck ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = False)
    (more: ¬((board.openTiles (board.settleRound loopTiles known (board.openTiles known))).size
      < (board.openTiles known).size)):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() => board.searchRest loopTiles known (chainEnds known) (board.openTiles known)) :=
  let settled := board.settleRound loopTiles known (board.openTiles known)
  rewrite Board.settlePockets.unfold board loopTiles known, empty then
    ifNotLess _ _ more (() => board.settlePockets loopTiles settled) (() =>
      board.searchRest loopTiles known (chainEnds known) (board.openTiles known))

theorem boolCases ∀ (b: Bool): b = True ∨ b = False := cases

theorem unionGet ∀ (known rest: Map Position Shape) (position: Position) (shape: Shape)
    (got: (known.union rest).get position = Some shape):
    known.get position = Some shape ∨ rest.get position = Some shape :=
  let either: (known.get position).orElse (rest.get position) = Some shape :=
    rewrite Map.getUnion known position rest at got then got
  match k: known.get position with
    | Some before => Inl either
    | None => Inr either

theorem searchRestOk ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (chains: Map LooseEnd ChainEnd) (open: Set Position) (result: Map Position Shape)
    (ran: Fail.toResult (() => board.searchRest loopTiles known chains open) = Ok result):
    ∃ (rest: Map Position Shape) => (board.pocketProblem loopTiles known chains open).solutionsUpTo 2 = Complete [rest]
      ∧ known.union rest = result :=
  match e: (board.pocketProblem loopTiles known chains open).solutionsUpTo 2 with
    | Complete [rest] => (rest, byComputing, Result.okInjective ran)

--| When no round makes progress, the one completion of every open tile settles them all.
theorem searchRestSound ∀ (grid: Grid Tile) (known result: Map Position Shape)
    (settled: Settled grid known)
    (ran: Fail.toResult (() =>
      (Board.ofGrid grid).searchRest (traceTiles grid) known (chainEnds known) ((Board.ofGrid grid).openTiles known))
      = Ok result):
    Settled grid result ∧ ∀ (position: Position) => HoldsTrace grid position → position ∈ result :=
  let board := Board.ofGrid grid
  let open := board.openTiles known
  let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) open
  let (rest, solved, same) := searchRestOk board (traceTiles grid) known (chainEnds known) open result ran
  let solution: problem.Solution rest := upToSound problem FewestCandidates 2 rest (rewrite solved then Inl byComputing)
  let inOpen := (position: Position) (inside: position ∈ open) => inside
  rewrite <- same then
    (
      {
        held = position member =>
          let (shape, got) := Map.getOfContains (known.union rest) position member
          match unionGet known rest position shape got with
            | Inl before => settled.held position (Map.containsOfGet known position shape before)
            | Inr there =>
              let inside :=
                completionWithin grid known rest open position solution (Map.containsOfGet rest position shape there)
              ((openMeans grid known position).forward inside).left,
        kept = position shape own got traced =>
          match unionGet known rest position shape got with
            | Inl before => settled.kept position shape own before traced
            | Inr there =>
              candidateKept grid position shape own
                (completionCandidate grid known rest open position shape solution there)
                traced,
        inEveryLoop = other loop position shape got =>
          match unionGet known rest position shape got with
            | Inl before => settled.inEveryLoop other loop position shape before
            | Inr there =>
              let within := settled.inEveryLoop other loop
              let cut := restrict other open
              let member :=
                ConstraintProblem.solutionsUpToComplete problem 2
                  [rest]
                  cut
                  (pocketLawful grid known other open loop within inOpen)
                  solved
                  (arithmetic)
                  (loopSolvesPocket grid known other open loop within inOpen)
              match member with
                | Inl isRest => restrictGet other open position shape (rewrite <- isRest then there)
                | Inr none => Void.impossible none
      },
      position holds =>
        if inKnown: position ∈ known then
          let (shape, got) := Map.getOfContains known position inKnown
          Map.containsOfGet (known.union rest) position shape (rewrite Map.getUnion known position rest, got)
        else
          let inside := (openMeans grid known position).backward (holds, inKnown)
          let (shape, got, _) := solution.left position inside
          Map.containsOfGet
            (known.union rest)
            position
            shape
            (rewrite Map.getUnion known position rest, getMissing known position inKnown, got)
    )

--| What `settlePockets` answers is settled and covers every tile that holds a trace.
--| Proof idea: induction on the number of open tiles; each round keeps what is known settled
--| (`roundSettled`), and the last step either has no open tile or is `searchRestSound`.
theorem settleSound ∀ (grid: Grid Tile) (known result: Map Position Shape)
    (settled: Settled grid known)
    (ran: Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known) = Ok result):
    Settled grid result ∧ ∀ (position: Position) => HoldsTrace grid position → position ∈ result
    decreasing ((Board.ofGrid grid).openTiles known).size
:=
  let board := Board.ofGrid grid
  let next := board.settleRound (traceTiles grid) known (board.openTiles known)
  match boolCases (board.openTiles known).isEmpty with
    | Inl empty =>
      let same: known = result :=
        Result.okInjective (Eq.trans (settleEmpty board (traceTiles grid) known empty).flipped ran)
      rewrite <- same then
        (
          settled,
          position holds =>
            if inKnown: position ∈ known then inKnown
            else
              let inside := (openMeans grid known position).backward (holds, inKnown)
              Void.impossible
                (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem (board.openTiles known) position inside).flipped empty))
        )
    | Inr notEmpty =>
      if less: (board.openTiles next).size < (board.openTiles known).size then
        settleSound grid next result
          (roundSettled grid known settled)
          (Eq.trans (settleProgress board (traceTiles grid) known notEmpty less).flipped ran)
      else
        searchRestSound grid known result settled
          (Eq.trans (settleStuck board (traceTiles grid) known notEmpty less).flipped ran)

-- With exactly one single-loop repair

--| Traces of the only single-loop repair are settled.
theorem uniqueSettled ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes)
    (held: ∀ (position ∈ known) => HoldsTrace grid position)
    (within: Within known shapes):
    Settled grid known :=
  let (((_, keeps), _), _, _) := loop
  {
    held,
    kept = position shape own got traced =>
      Option.someInjective (Eq.trans (within position shape got).flipped (keeps position own traced)),
    inEveryLoop = other otherLoop => rewrite only other otherLoop then within
  }

--| Settled traces of a single-loop repair that cover every tile holding a trace are all of it.
theorem coveredEqual ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (covers: ∀ (position: Position) => HoldsTrace grid position → position ∈ known):
    known = shapes :=
  let ((((shapesCover, _), _), _, _)) := loop
  Map.ext known shapes (position =>
    match found: known.get position with
      | Some shape => (within position shape found).flipped
      | None =>
        (getMissing shapes position (inShapes =>
          let (shape, got) :=
            Map.getOfContains known position (covers position ((shapesCover position).forward inShapes))
          Option.noneNotSome shape (Eq.trans found.flipped got))).flipped)

--| The open tiles filled in from the only single-loop repair give that repair.
theorem unionRestrict ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes):
    known.union (restrict shapes ((Board.ofGrid grid).openTiles known)) = shapes :=
  let ((((shapesCover, _), _), _, _)) := loop
  let open := (Board.ofGrid grid).openTiles known
  Map.ext _ shapes (position =>
    rewrite unionRestrictGet grid known shapes position then
      match k: known.get position with
        | Some shape => (within position shape k).flipped
        | None =>
          match c: open.contains position with
            | True => byComputing
            | False =>
              (getMissing shapes position (inShapes =>
                let holds := (shapesCover position).forward inShapes
                let inside := (openMeans grid known position).backward (
                  holds,
                  held =>
                    match Map.getOfContains known position held with
                      | (shape, got) => Option.noneNotSome shape (Eq.trans k.flipped got)
                )
                Bool.falseNotTrue (Eq.trans c.flipped inside))).flipped)

--| A completion of the open tiles is what it fills in around the traces known.
theorem restRestrict ∀ (grid: Grid Tile) (known rest: Map Position Shape)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest):
    restrict (known.union rest) ((Board.ofGrid grid).openTiles known) = rest :=
  let open := (Board.ofGrid grid).openTiles known
  let (_, outside, _) := solution
  Map.ext _ rest (position =>
    rewrite Map.getFilter (known.union rest) position _ then
      match c: open.contains position with
        | True =>
          rewrite Map.getUnion known position rest, knownMissing grid known position c then
            (match rest.get position with
              | Some _ | None => byComputing)
        | False =>
          let missing: position ∉ open := inside => Bool.falseNotTrue (Eq.trans c.flipped inside)
          rewrite outside position missing then
            (match (known.union rest).get position with
              | Some _ | None => byComputing))

--| A completion of every open tile around traces of a single-loop repair is itself a single loop:
theorem inDirections ∀ (direction: Direction): direction ∈ directions := match direction with
  | Up => Inl byComputing
  | Right => Inr (Inl byComputing)
  | Down => Inr (Inr (Inl byComputing))
  | Left => Inr (Inr (Inr (Inl byComputing)))

--| A completion's shape meets each settled neighbour.
theorem completionMeetsKnown ∀ (grid: Grid Tile) (known completion: Map Position Shape) (pocket: Set Position)
    (position neighbour: Position) (direction: Direction) (shape other: Shape)
    (solution: ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution completion)
    (got: completion.get position = Some shape)
    (step: position.step direction = Some neighbour)
    (settled: known.get neighbour = Some other):
    shape.meets other direction = True :=
  let board := Board.ofGrid grid
  let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) pocket
  let inside :=
    completionWithin grid known completion pocket position solution (Map.containsOfGet completion position shape got)
  let (value, gotValue, declared) := solution.left position inside
  let same: value = shape := Option.someInjective (Eq.trans gotValue.flipped got)
  let meetsAll := (direction: Direction) =>
    position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction)
  let fits := (shape: Shape) =>
    directions.all (direction =>
      position.step direction |> .flatMap known.get |> .all (neighbour => shape.meets neighbour direction))
  let reads: problem.values position = Among ((board.getCandidateShapes position).filter fits) := byComputing
  let member := declared _ reads
  let fitsShape: fits shape = True :=
    rewrite <- same then ((Set.containsFilterIff (board.getCandidateShapes position) value fits).forward member).right
  let towards := (List.allReads directions meetsAll).forward fitsShape direction (inDirections direction)
  rewrite step, settled at towards then towards

theorem pocketLinkHolds ∀ (grid: Grid Tile) (known completion: Map Position Shape) (pocket: Set Position)
    (position neighbour: Position) (direction: Direction) (shape other: Shape)
    (solution: ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution completion)
    (forward: direction ∈ [Right, Down])
    (inside: position ∈ pocket)
    (neighbourInside: neighbour ∈ pocket)
    (step: position.step direction = Some neighbour)
    (got: completion.get position = Some shape)
    (gotThere: completion.get neighbour = Some other):
    shape.meets other direction = True :=
  let link := makeConnectivityConstraint position neighbour direction
  let made: (position.step direction
    |> .filter (∈ pocket)
    |> .map (neighbour => makeConnectivityConstraint position neighbour direction))
    = Some link :=
    rewrite step, neighbourInside
  let inLinks: link ∈ linksWithin (∈ pocket) position :=
    (List.memFilterMap _ link [Right, Down]).backward (direction, forward, made)
  let inAll: link ∈ pocket.toList.flatMap (linksWithin (∈ pocket)) :=
    (List.memFlatMap _ link pocket.toList).backward (position, (Set.memToList pocket position).backward inside, inLinks)
  let member: link ∈ ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).constraints :=
    List.memAppendLeft link _ _ inAll
  let holds := solution.right.right link member
  rewrite got, gotThere at holds then holds

--| Neighbouring tiles of a completion meet.
theorem completionMeets ∀ (grid: Grid Tile) (known completion: Map Position Shape) (pocket: Set Position)
    (position neighbour: Position) (direction: Direction) (shape other: Shape)
    (solution: ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).Solution completion)
    (step: position.step direction = Some neighbour)
    (got: completion.get position = Some shape)
    (gotThere: completion.get neighbour = Some other):
    shape.meets other direction = True :=
  let inside :=
    completionWithin grid known completion pocket position solution (Map.containsOfGet completion position shape got)
  let neighbourInside :=
    completionWithin grid known completion pocket neighbour solution
      (Map.containsOfGet completion neighbour other gotThere)
  let back: neighbour.step direction.opposite = Some position := stepOpposite position direction neighbour step
  let flipped := (backwards: direction.opposite ∈ [Right, Down]) =>
    let theirs :=
      pocketLinkHolds grid known completion pocket neighbour position direction.opposite other shape solution backwards
          neighbourInside inside back gotThere got
    (meetsIff shape other direction).backward
      ((agreesFlip shape other direction).backward ((meetsIff other shape direction.opposite).forward theirs))
  match direction with
    | Right =>
      pocketLinkHolds grid known completion pocket position neighbour Right shape other solution
        (Inl byComputing)
        inside
        neighbourInside
        step
        got
        gotThere
    | Down =>
      pocketLinkHolds grid known completion pocket position neighbour Down shape other solution
        (Inr (Inl byComputing))
        inside
        neighbourInside
        step
        got
        gotThere
    | Left => flipped (Inl byComputing)
    | Up => flipped (Inr (Inl byComputing))

theorem notHeld ∀ (shapes: Map Position Shape) (position: Position)
    (missing: shapes.get position = None):
    position ∉ shapes :=
  held =>
    let (shape, got) := Map.getOfContains shapes position held
    Option.noneNotSome shape (Eq.trans missing.flipped got)

theorem mergedKnown ∀ (known rest: Map Position Shape) (position: Position) (shape: Shape)
    (got: known.get position = Some shape):
    (known.union rest).get position = Some shape :=
  rewrite Map.getUnion known position rest, got

theorem mergedRest ∀ (known rest: Map Position Shape) (position: Position) (shape: Shape)
    (missing: known.get position = None)
    (got: rest.get position = Some shape):
    (known.union rest).get position = Some shape :=
  rewrite Map.getUnion known position rest, missing, got

--| A completion of every open tile gives a trace to each tile not settled.
theorem restFound ∀ (grid: Grid Tile) (known rest: Map Position Shape) (position: Position)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest)
    (unsettled: known.get position = None)
    (holds: HoldsTrace grid position):
    ∃ (shape: Shape) => rest.get position = Some shape :=
  let (shape, got, _) :=
    solution.left position ((openMeans grid known position).backward (holds, notHeld known position unsettled))
  (shape, got)

--| Settled tiles and a completion of every open tile make a joined repair: each settled tile is the
--| single loop's, which is joined, and the completion meets its settled neighbours and its own.
theorem mergedJoined ∀ (grid: Grid Tile) (known shapes rest: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (settled: Settled grid known)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest):
    Joined (known.union rest) :=
  let open := (Board.ofGrid grid).openTiles known
  let (((covers, _), joined), _, _) := loop
  let within := settled.inEveryLoop shapes loop
  let found := (position: Position) (unsettled: known.get position = None) (holds: HoldsTrace grid position) =>
    restFound grid known rest position solution unsettled holds
  let fromRest := (position: Position) (shape: Shape) (got: rest.get position = Some shape) =>
    knownMissing grid known position
      (completionWithin grid known rest open position solution (Map.containsOfGet rest position shape got))
  position shape direction got =>
    match k: known.get position with
      | Some settledAs =>
        let sameShape: settledAs = shape :=
          Option.someInjective (Eq.trans (mergedKnown known rest position settledAs k).flipped got)
        let onLoop: shapes.get position = Some shape := within position shape (rewrite <- sameShape then k)
        let theirs :=
          (neighbour: Position) (other: Shape) (step: position.step direction = Some neighbour)
              (gotThere: rest.get neighbour = Some other) =>
            (meetsIff other shape direction.opposite).forward
              (completionMeetsKnown grid known rest open neighbour position direction.opposite other shape solution
                  gotThere
                  (stepOpposite position direction neighbour step)
                  (rewrite <- sameShape then k))
        {
          forward = connects =>
            let (neighbour, other, step, gotThere, back) := (joined position shape direction onLoop).forward connects
            match kn: known.get neighbour with
              | Some settledThere =>
                let sameThere: settledThere = other :=
                  Option.someInjective (Eq.trans (within neighbour settledThere kn).flipped gotThere)
                (neighbour, other, step, mergedKnown known rest neighbour other (rewrite <- sameThere then kn), back)
              | None =>
                let holds := (covers neighbour).forward (Map.containsOfGet shapes neighbour other gotThere)
                let (completed, gotRest) := found neighbour kn holds
                let agrees := theirs neighbour completed step gotRest
                (
                  neighbour,
                  completed,
                  step,
                  mergedRest known rest neighbour completed kn gotRest,
                  agrees.backward (rewrite oppositeOpposite direction then connects)
                ),
          backward = (neighbour, other, step, gotThere, back) =>
            match unionGet known rest neighbour other gotThere with
              | Inl kn => (joined position shape direction onLoop).backward (
                neighbour,
                other,
                step,
                within neighbour other kn,
                back
              )
              | Inr rn =>
                let agrees := theirs neighbour other step rn
                rewrite <- oppositeOpposite direction then agrees.forward back
        }
      | None =>
        let gotRest: rest.get position = Some shape := match unionGet known rest position shape got with
          | Inl kn => Void.impossible (Option.noneNotSome shape (Eq.trans k.flipped kn))
          | Inr rn => rn
        let towardsKnown :=
          (neighbour: Position) (other: Shape) (step: position.step direction = Some neighbour)
              (kn: known.get neighbour = Some other) =>
            (meetsIff shape other direction).forward
              (completionMeetsKnown grid known rest open position neighbour direction shape other solution gotRest step
                  kn)
        let towardsRest :=
          (neighbour: Position) (other: Shape) (step: position.step direction = Some neighbour)
              (rn: rest.get neighbour = Some other) =>
            (meetsIff shape other direction).forward
              (completionMeets grid known rest open position neighbour direction shape other solution step gotRest rn)
        {
          forward = connects =>
            let candidate := completionCandidate grid known rest open position shape solution gotRest
            let (_, toward) := (candidateIff grid position shape).forward candidate
            let (neighbour, step, holds) := toward direction connects
            match kn: known.get neighbour with
              | Some other => (
                neighbour,
                other,
                step,
                mergedKnown known rest neighbour other kn,
                (towardsKnown neighbour other step kn).forward connects
              )
              | None =>
                let (other, rn) := found neighbour kn holds
                (
                  neighbour,
                  other,
                  step,
                  mergedRest known rest neighbour other kn rn,
                  (towardsRest neighbour other step rn).forward connects
                ),
          backward = (neighbour, other, step, gotThere, back) =>
            match unionGet known rest neighbour other gotThere with
              | Inl kn => (towardsKnown neighbour other step kn).backward back
              | Inr rn => (towardsRest neighbour other step rn).backward back
        }

--| Settled tiles and a completion of every open tile give a trace to exactly the tiles that hold one,
--| keeping each undamaged trace's shape.
theorem mergedRepair ∀ (grid: Grid Tile) (known rest: Map Position Shape)
    (settled: Settled grid known)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest):
    Repair grid (known.union rest) :=
  let open := (Board.ofGrid grid).openTiles known
  let merged := known.union rest
  (
    position =>
      {
        forward = held =>
          let (shape, got) := Map.getOfContains merged position held
          match unionGet known rest position shape got with
            | Inl kn => settled.held position (Map.containsOfGet known position shape kn)
            | Inr rn =>
              ((openMeans grid known position).forward
                (completionWithin grid known rest open position solution
                  (Map.containsOfGet rest position shape rn))).left,
        backward = holds =>
          match k: known.get position with
            | Some shape => Map.containsOfGet merged position shape (mergedKnown known rest position shape k)
            | None =>
              let (shape, got, _) :=
                solution.left position ((openMeans grid known position).backward (holds, notHeld known position k))
              Map.containsOfGet merged position shape (mergedRest known rest position shape k got)
      },
    position own traced =>
      match k: known.get position with
        | Some shape =>
          let same := settled.kept position shape own k traced
          mergedKnown known rest position own (rewrite <- same then k)
        | None =>
          let inOpen := (openMeans grid known position).backward (Inr (own, traced), notHeld known position k)
          let (shape, got, _) := solution.left position inOpen
          let same :=
            candidateKept grid position shape own
              (completionCandidate grid known rest open position shape solution got)
              traced
          mergedRest known rest position own k (rewrite <- same then got)
  )

--| no loop closes early, so the one through an open tile passes every tile.
theorem restLoop ∀ (grid: Grid Tile) (known shapes rest: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (settled: Settled grid known)
    (someOpen: ((Board.ofGrid grid).openTiles known).isEmpty = False)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest):
    SingleLoop grid (known.union rest) :=
  let open := (Board.ofGrid grid).openTiles known
  let merged := known.union rest
  let joinedM := mergedJoined grid known shapes rest loop settled solution
  let repairM := mergedRepair grid known rest settled solution
  let (covers, _) := repairM
  let fromRest := (position: Position) (shape: Shape) (got: rest.get position = Some shape) =>
    knownMissing grid known position
      (completionWithin grid known rest open position solution (Map.containsOfGet rest position shape got))
  let (start, startOpen) := Set.memOfNotEmpty open someOpen
  let startOut := knownMissing grid known start startOpen
  let (startsAs, gotRest) :=
    restFound grid known rest start solution startOut ((openMeans grid known start).forward startOpen).left
  let found := mergedRest known rest start startsAs startOut gotRest
  let startHeld := Map.containsOfGet merged start startsAs found
  let outOfKeys: ∀ (other ∈ merged) => other ∉ merged.keySet → Void := other otherHeld missing =>
    missing (inKeySet merged other otherHeld)
  let (length, closes) :=
    followCloses merged start start startsAs.ends.one merged.keySet startsAs joinedM found
      (endsOneConnects startsAs)
      (Inl byComputing)
      (other next otherHeld missing _ => (outOfKeys other otherHeld missing).impossible)
      (other otherHeld missing _ => (outOfKeys other otherHeld missing).impossible)
  let (restSet, walked) :=
    followLoop merged start start startsAs.ends.one merged.keySet length startsAs found
      (endsOneConnects startsAs)
      (Inl byComputing)
      closes
  let tiles: traceTiles grid = merged.keySet := Set.extIff (traceTiles grid) merged.keySet (position =>
    {
      forward = listed =>
        inKeySet merged position ((covers position).backward ((variablesIff grid position).forward listed)),
      backward = keyed =>
        (variablesIff grid position).backward ((covers position).forward (heldOfKeySet merged position keyed))
    })
  let chained :=
    plainChained merged known rest start start startsAs.ends.one
      (traceTiles grid)
      merged.keySet
      length
      (mergedKnown known rest)
      (position shape got => mergedRest known rest position shape (fromRest position shape got) got)
      (unionGet known rest)
      startOut
      (Inr startOut)
      (position held => rewrite tiles then held)
      closes
  let early: noEarlyLoop (traceTiles grid) (chainEnds known) open ∈ ((Board.ofGrid grid).pocketProblem
    (traceTiles grid)
    known
    (chainEnds known)
    open).constraints :=
    List.memAppendRight _ _ _ (Inl byComputing)
  let holds := solution.right.right _ early
  let noEarly: closesEarly (traceTiles grid) (chainEnds known) rest = False :=
    match c: closesEarly (traceTiles grid) (chainEnds known) rest with | False => byComputing
  let atStart := Map.anyFalseGet rest _ noEarly start startsAs gotRest
  let notShort: ¬(length < (traceTiles grid).size) := short =>
    Bool.falseNotTrue (rewrite chained, short at atStart then atStart).flipped
  let sizes: (traceTiles grid).size = merged.keySet.size := Eq.cong Set.size tiles
  let startLeft: start ∈ restSet := match left: restSet.contains start with
    | True => left
    | False =>
      ((walked.visited start (inKeySet merged start startHeld) (missingOf restSet _ left)).notStart
          byComputing).impossible
  let positive := Set.sizePositive restSet start startLeft
  let one: restSet.size = 1 := arithmetic [walked.counted]
  let fromStart: ∀ (position ∈ merged) => Relation.Reaches (Linked merged) start position := position held =>
    match left: restSet.contains position with
      | True =>
        rewrite onlyMember restSet start position one startLeft left then Relation.reachesRefl (Linked merged) start
      | False => (walked.visited position (inKeySet merged position held) (missingOf restSet _ left)).reached
  (
    (repairM, joinedM),
    (start, startHeld),
    a b aHeld bHeld =>
      Relation.reachesTrans
        (Linked merged)
        (Relation.reachesSymmetric (Linked merged) (linkedSymmetric merged) start a (fromStart a aHeld))
        (fromStart b bHeld)
  )

--| Search over the open tiles never runs into a tile without finite candidates: each starts with
--| the shapes that fit it.
theorem pocketBounded ∀ (grid: Grid Tile) (known: Map Position Shape) (pocket variables: Set Position)
    (n: Nat) (found: List (Map Position Shape)):
    ((Board.ofGrid grid).pocketProblem (traceTiles grid) known (chainEnds known) pocket).solutionsUpTo n
      ≠ Unbounded variables found :=
  Aoc.Common.Proofs.Bounded.ConstraintProblem.searchFromBounded _ (Some n) FewestCandidates variables found (x member =>
    (_, byComputing))

--| A completion of the open tiles, with the traces known, is the only single-loop repair.
theorem restIsLoop ∀ (grid: Grid Tile) (known shapes rest: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes)
    (settled: Settled grid known)
    (someOpen: ((Board.ofGrid grid).openTiles known).isEmpty = False)
    (solution: ((Board.ofGrid grid).pocketProblem
          (traceTiles grid)
          known
          (chainEnds known)
          ((Board.ofGrid grid).openTiles known)).Solution rest):
    known.union rest = shapes :=
  only (known.union rest) (restLoop grid known shapes rest loop settled someOpen solution)

theorem searchRestAt ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (chains: Map LooseEnd ChainEnd) (open: Set Position) (rest: Map Position Shape)
    (solved: (board.pocketProblem loopTiles known chains open).solutionsUpTo 2 = Complete [rest]):
    Fail.toResult (() => board.searchRest loopTiles known chains open) = Ok (known.union rest) :=
  rewrite solved

--| With exactly one single-loop repair, the search over the open tiles finds it alone.
theorem searchRestAnswers ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes)
    (settled: Settled grid known)
    (someOpen: ((Board.ofGrid grid).openTiles known).isEmpty = False):
    Fail.toResult (() =>
      (Board.ofGrid grid).searchRest (traceTiles grid) known (chainEnds known) ((Board.ofGrid grid).openTiles known))
      = Ok shapes :=
  let board := Board.ofGrid grid
  let open := board.openTiles known
  let problem := board.pocketProblem (traceTiles grid) known (chainEnds known) open
  let within := settled.inEveryLoop shapes loop
  let lawful := pocketLawful grid known shapes open loop within (position inside => inside)
  let cut := restrict shapes open
  let cutSolution := loopSolvesPocket grid known shapes open loop within (position inside => inside)
  match solved: problem.solutionsUpTo 2 with
    | Complete [] =>
      Void.impossible (ConstraintProblem.solutionsUpToComplete problem 2 [] cut lawful solved (arithmetic) cutSolution)
    | Complete [rest] =>
      let solution := upToSound problem FewestCandidates 2 rest (rewrite solved then Inl byComputing)
      rewrite searchRestAt board (traceTiles grid) known (chainEnds known) open rest solved then
        Eq.cong Ok (restIsLoop grid known shapes rest loop only settled someOpen solution)
    | Complete [first, second, ..more] =>
      let (firstSolution, secondSolution, different) :=
        firstTwo problem FewestCandidates first second more (rewrite solved)
      let firstIs := restIsLoop grid known shapes first loop only settled someOpen firstSolution
      let secondIs := restIsLoop grid known shapes second loop only settled someOpen secondSolution
      let firstCut := restRestrict grid known first firstSolution
      let secondCut := restRestrict grid known second secondSolution
      Void.impossible
        (different
          (calc first
            _ = restrict (known.union first) open := firstCut.flipped
            _ = restrict shapes open := rewrite firstIs
            _ = restrict (known.union second) open := rewrite secondIs
            _ = second := secondCut))
    | Unbounded variables found => Void.impossible (pocketBounded grid known open variables 2 found solved)

--| Starting from traces of the only single-loop repair, `settlePockets` answers with that repair.
--| Proof idea: induction on the number of open tiles, as for `settleSound`; with no open tile the
--| traces known are the repair (`coveredEqual`), and the last search finds it (`searchRestAnswers`).
theorem settleAnswers ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes)
    (held: ∀ (position ∈ known) => HoldsTrace grid position)
    (within: Within known shapes):
    Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known) = Ok shapes
    decreasing ((Board.ofGrid grid).openTiles known).size
:=
  let board := Board.ofGrid grid
  let next := board.settleRound (traceTiles grid) known (board.openTiles known)
  let settled := uniqueSettled grid known shapes loop only held within
  match boolCases (board.openTiles known).isEmpty with
    | Inl empty =>
      let covers: ∀ (position: Position) => HoldsTrace grid position → position ∈ known := position holds =>
        if inKnown: position ∈ known then inKnown
        else
          let inside := (openMeans grid known position).backward (holds, inKnown)
          Void.impossible
            (Bool.falseNotTrue (Eq.trans (Set.notEmptyOfMem (board.openTiles known) position inside).flipped empty))
      rewrite settleEmpty board (traceTiles grid) known empty then
        Eq.cong Ok (coveredEqual grid known shapes loop within covers)
    | Inr notEmpty =>
      if less: (board.openTiles next).size < (board.openTiles known).size then
        let nextSettled := roundSettled grid known settled
        rewrite settleProgress board (traceTiles grid) known notEmpty less then
          settleAnswers grid next shapes loop only nextSettled.held (nextSettled.inEveryLoop shapes loop)
      else
        rewrite settleStuck board (traceTiles grid) known notEmpty less then
          searchRestAnswers grid known shapes loop only settled notEmpty

-- The answers

theorem solvePart2Conflict ∀ (grid: Grid Tile) (position: Position) (place: Nat)
    (conflict: (Board.ofGrid grid).asConstraintProblem.deduce = Conflict position place):
    ∃ (message: Text) => Fail.toResult (() => solvePart2 grid) = Err message :=
  (_, rewrite conflict)

theorem solvePart2Deduced ∀ (grid: Grid Tile) (known: Map Position Shape)
    (deduced: (Board.ofGrid grid).asConstraintProblem.deduce = Deduced known):
    Fail.toResult (() => solvePart2 grid)
      = Result.flatMap (Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known)) (shapes =>
        if isSingleLoop shapes then Ok (totalPrintTime shapes) else Err "the repaired board isn't a single loop") :=
  rewrite deduced then
    match reify (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known) with
      | return shapes =>
        (match isSingleLoop shapes with
          | True | False => byComputing)
      | Fail.stop message, _ => byComputing

--| A repair that covers every tile holding a trace, keeps every undamaged one and passes the loop
--| check is a single loop.
theorem settledLoop ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (settled: Settled grid shapes)
    (covers: ∀ (position: Position) => HoldsTrace grid position → position ∈ shapes)
    (accepted: isSingleLoop shapes = True):
    SingleLoop grid shapes :=
  let (joined, someTrace, connected) := (isSingleLoopMeans shapes).forward accepted
  let repair: Repair grid shapes := (
    position => { forward = settled.held position, backward = covers position },
    position own traced =>
      let (shape, found) := Map.getOfContains shapes position (covers position (Inr (own, traced)))
      rewrite found then Eq.cong Some (settled.kept position shape own found traced)
  )
  ((repair, joined), someTrace, connected)

theorem getMissing ∀ (shapes: Map Position Shape) (position: Position)
    (missing: position ∉ shapes):
    shapes.get position = None :=
  match found: shapes.get position with
    | Some shape => Void.impossible (missing (Map.containsOfGet shapes position shape found))
    | None => byComputing

--| A settled repair covering every tile that holds a trace is the only single-loop repair there is.
theorem settledOnly ∀ (grid: Grid Tile) (shapes other: Map Position Shape)
    (settled: Settled grid shapes)
    (covers: ∀ (position: Position) => HoldsTrace grid position → position ∈ shapes)
    (loop: SingleLoop grid other):
    other = shapes :=
  let within := settled.inEveryLoop other loop
  let (((otherCovers, _), _), _, _) := loop
  Map.ext other shapes (position =>
    match found: shapes.get position with
      | Some shape => within position shape found
      | None => getMissing other position (inOther =>
        let (shape, got) := Map.getOfContains shapes position (covers position ((otherCovers position).forward inOther))
        Option.noneNotSome shape (Eq.trans found.flipped got)))

theorem deduceCases ∀ (grid: Grid Tile):
    (∃ (known: Map Position Shape) => (Board.ofGrid grid).asConstraintProblem.deduce = Deduced known)
      ∨ ∃ (position: Position) (place: Nat) => (Board.ofGrid grid).asConstraintProblem.deduce
        = Conflict position place :=
  match deduced: (Board.ofGrid grid).asConstraintProblem.deduce with
    | Deduced known => Inl (known, byComputing)
    | Conflict position place => Inr (position, place, byComputing)

--| An answer from part 2 is the print time of the board's only single-loop repair.
theorem part2Sound ∀ (grid: Grid Tile) (time: Nat)
    (solved: Fail.toResult (() => solvePart2 grid) = Ok time):
    Part2Answer grid time :=
  match deduceCases grid with
    | Inl (known, deduced) =>
      let steps: Result.flatMap
        (Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known))
        (shapes =>
          if isSingleLoop shapes then Ok (totalPrintTime shapes) else Err "the repaired board isn't a single loop")
        = Ok time :=
        Eq.trans (solvePart2Deduced grid known deduced).flipped solved
      Result.flatMapEqOk _ _ time steps (result ran answered =>
        match accepted: isSingleLoop result with
          | True =>
            let (settledResult, covers) := settleSound grid known result (deduceSettled grid known deduced) ran
            let same: totalPrintTime result = time := Result.okInjective answered
            (
              result,
              settledLoop grid result settledResult covers accepted,
              rewrite <- printTimeMeans result then same,
              other loop => settledOnly grid result other settledResult covers loop
            ))
    | Inr (position, place, deduced) =>
      let (message, failed) := solvePart2Conflict grid position place deduced
      Void.impossible (Result.errNotOk (Eq.trans failed.flipped solved))

--| Part 2 answers whenever the board has exactly one single-loop repair: part 1's deductions are
--| traces of it (`deduceSettled`), so `settleAnswers` gives it, and it passes the loop check.
theorem part2Answers ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes):
    Fail.toResult (() => solvePart2 grid) = Ok (printTime shapes) :=
  let ((_, joined), someTrace, connected) := loop
  match deduceCases grid with
    | Inl (known, deduced) =>
      let settled := deduceSettled grid known deduced
      let accepted := (isSingleLoopMeans shapes).backward (joined, someTrace, connected)
      rewrite solvePart2Deduced grid known deduced,
          settleAnswers grid known shapes loop only settled.held (settled.inEveryLoop shapes loop),
          accepted,
          printTimeMeans shapes
    | Inr (position, place, deduced) =>
      Void.impossible
        (ConstraintProblem.deduceConflict _ position place shapes
          (problemLawful grid)
          deduced
          (repairSolution grid shapes loop.left))

-- From the input text

--| An answer part 2 gives for the input is the print time of the only single-loop repair of the board
--| it sketches.
theorem part2SoundFromInput ∀ (input: Text) (time: Nat)
    (solved: Fail.toResult (() => parseBoard input |> solvePart2) = Ok time):
    ∃ (grid: Grid Tile) => Sketches input grid ∧ Part2Answer grid time :=
  Fail.thenEqOk [t := () => parseBoard input] [k := solvePart2] solved (grid parsed answered =>
    (grid, parseSketched input grid parsed, part2Sound grid time answered))

--| Part 2 answers for any input sketching a board with exactly one single-loop repair.
theorem part2AnswersFromInput ∀ (input: Text) (grid: Grid Tile) (shapes: Map Position Shape)
    (sketched: Sketches input grid)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes):
    Fail.toResult (() => parseBoard input |> solvePart2) = Ok (printTime shapes) :=
  rewrite Fail.toResultThen (() => parseBoard input) solvePart2, parseComplete input grid sketched then
    part2Answers grid shapes loop only
