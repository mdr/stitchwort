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
  inSingleton,
  printTimeMeans,
  problemLawful,
  repairSolution,
  variablesIff
)
import Aoc.Year2026.Day09.Proofs.Loop (..)
import Aoc.Year2026.Day09.Proofs.Shapes (..)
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
  Pruning,
  Store,
  Unbounded
)
import Aoc.Common.Proofs (..)
import Aoc.Common.Proofs.Consistency (..)
import Std (Bool, DecEq, Eq, Fail, Graph, List, Map, Nat, Option, Relation, Result, Set, Text, Void)
import Aoc.Year2026.Day09.Proofs.Chains (..)
import Aoc.Year2026.Day09.Proofs.Fresh (..)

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
              | Inr none => cases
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

--| What one round of `settlePockets` knows, as the program computes it: `known`, and each shape on which
--| every completion of its pocket of `open` tiles agrees.
def settleRound (board: Board) (loopTiles: Set Position) (known: Map Position Shape) (open: Set Position):
    Map Position Shape :=
  let pockets :=
    Graph.fromNeighbours (position => directions.filterMap position.step |> .filter (∈ open)) open.toList |> .components
  let chains := chainEnds known
  let agreed := pockets.flatMap (pocket =>
    match (board.pocketProblem loopTiles known chains pocket).solutions with
      | Complete found => agreedShapes pocket found
      | Unbounded _ _ => [])
  known.union agreed.toMap

--| What a round knows is what was known, or a shape every completion of a pocket agrees on.
theorem roundGet ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape) (open: Set Position)
    (position: Position) (shape: Shape)
    (got: (settleRound board loopTiles known open).get position = Some shape):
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
  Map.getNoneOfNotMem known position ((openMeans grid known position).forward inside).right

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
    | Inr (Inr none) => cases

theorem connectivityLawful ∀ (position neighbour: Position) (direction: Direction):
    (makeConnectivityConstraint position neighbour direction).Lawful :=
  Constraint.linkLawful position neighbour
    (mine theirs => mine.meets theirs direction)
    [Propagator.full]
    (make listed =>
      match listed with
        | Inl same => rewrite <- same then Propagator.fullLawful _ _ _ [Propagator.full]
        | Inr none => cases)

theorem notClosedEarly ∀ (loopTiles: Set Position) (chains: Map LooseEnd ChainEnd) (completion: Map Position Shape)
    (start: Position) (shape: Shape) (length: Nat)
    (none: closesEarly loopTiles chains completion = False)
    (got: completion.get start = Some shape)
    (walk: follow completion.get chains start start shape.ends.one loopTiles = Some (Loop length))
    (shorter: length < loopTiles.size):
    Void :=
  let missed := Map.anyFalseGet completion _ none start shape got
  rewrite walk, shorter at missed then cases

theorem storeHasOf ∀ (store: Store Position Shape) (a: Map Position Shape) (position: Position)
    (shape: Shape) (admits: store.Admits a)
    (got: a.get position = Some shape):
    store.Has position :=
  match has: store.has position with
    | True => has
    | False =>
      Void.impossible (Option.noneNotSome shape (Eq.trans (admits.right position Bool.falseNotTrue).flipped got))

--| A completion over the pocket's tiles gives no settled tile a shape.
theorem completionOut ∀ (grid: Grid Tile) (known: Map Position Shape) (pocket: Set Position)
    (store: Store Position Shape) (a: Map Position Shape) (position: Position) (shape: Shape)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known)
    (over: ∀ (x: Position) => store.Has x ↔ x ∈ pocket) (admits: store.Admits a)
    (got: a.get position = Some shape):
    known.get position = None :=
  knownMissing grid known position
    (inOpen position ((over position).forward (storeHasOf store a position shape admits got)))

theorem completionIn ∀ (grid: Grid Tile) (known: Map Position Shape) (pocket: Set Position)
    (store: Store Position Shape) (a: Map Position Shape)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known)
    (over: ∀ (x: Position) => store.Has x ↔ x ∈ pocket) (admits: store.Admits a):
    Within a (known.union a) :=
  position shape got =>
    rewrite Map.getUnion known position a,
        completionOut grid known pocket store a position shape inOpen over admits got,
        got

--| The settled tiles and a completion over the pocket's tiles hold traces.
theorem mergedTrace ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (store: Store Position Shape) (a: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known)
    (over: ∀ (x: Position) => store.Has x ↔ x ∈ pocket)
    (admits: store.Admits a) (position: Position) (shape: Shape)
    (got: (known.union a).get position = Some shape):
    position ∈ traceTiles grid :=
  let (((covers, _), _), _, _) := loop
  match Map.getUnionElim known a position shape got with
    | Inl inKnown =>
      (variablesIff grid position).backward
        ((covers position).forward (Map.containsOfGet shapes position shape (within position shape inKnown)))
    | Inr inCompletion =>
      let inside := inOpen position ((over position).forward (storeHasOf store a position shape admits inCompletion))
      (variablesIff grid position).backward ((openMeans grid known position).forward inside).left

--| Each of `noEarlyLoop`'s prunings keeps a completion that closes no loop early, on a store over the
--| pocket's tiles that admits it.
--| Proof idea: the settled tiles and the completion together make one map, over which a walk from
--| a tile or the gap is a plain walk that never revisits a tile (`Fresh`). A loop the store's walk
--| closes is then one the completion closes, no longer than the board's traces (`loopBound`); and
--| with the joining shape at a gap both of a tile's walks reach, the walk from the gap goes back
--| along one walk and on along the other, closing a loop that short (`loopThroughGap`).
theorem earlyPermits ∀ (grid: Grid Tile) (known shapes: Map Position Shape) (pocket: Set Position)
    (store: Store Position Shape) (a: Map Position Shape) (tile: Position) (q: Pruning Position Shape)
    (loop: SingleLoop grid shapes)
    (within: Within known shapes)
    (inOpen: pocket ⊆ (Board.ofGrid grid).openTiles known)
    (over: ∀ (x: Position) => store.Has x ↔ x ∈ pocket) (admits: store.Admits a)
    (held: (!closesEarly (traceTiles grid) (chainEnds known) a) = True)
    (inTile: q ∈ earlyLoopPrunings (traceTiles grid) (chainEnds known) pocket store tile):
    q.Permits store a :=
  let none: closesEarly (traceTiles grid) (chainEnds known) a = False :=
    match early: closesEarly (traceTiles grid) (chainEnds known) a with | False => byComputing
  let knownIn: Within known (known.union a) := position shape got => rewrite Map.getUnion known position a, got
  let aIn := completionIn grid known pocket store a inOpen over admits
  let shapeIn: ∀ (position: Position) (shape: Shape) => store.value position = Some shape
    → (known.union a).get position = Some shape :=
    position shape settled => aIn position shape (Store.valueAdmits store a position shape admits settled)
  let inside := mergedTrace grid known shapes pocket store a loop within inOpen over admits
  match settled: store.value tile with
    | Some shape =>
      let aTile := Store.valueAdmits store a tile shape admits settled
      let tileShape := aIn tile shape aTile
      let tileOut := completionOut grid known pocket store a tile shape inOpen over admits aTile
      match oneWay: follow store.value (chainEnds known) tile tile shape.ends.one (traceTiles grid) with
        | Some (Loop length) =>
          match full: length == (traceTiles grid).size with
            | False =>
              match inTile with
                | Inl same =>
                  rewrite <- same then
                    (_ _ _ =>
                      let (bounded, plain) :=
                        loopBound
                          (known.union a)
                          known
                          store.value
                          tile
                          shape
                          length
                          (traceTiles grid)
                          knownIn
                          shapeIn
                          tileOut
                          inside
                          tileShape
                          oneWay
                      let aLoop :=
                        plainChained
                          (known.union a)
                          known
                          a
                          tile
                          tile
                          shape.ends.one
                          (traceTiles grid)
                          (traceTiles grid)
                          length
                          knownIn
                          aIn
                          (Map.getUnionElim known a)
                          tileOut
                          (Inr tileOut)
                          (Set.subsetRefl (traceTiles grid))
                          plain
                      let differs: length ≠ (traceTiles grid).size :=
                        DecEq.soundFalse length (traceTiles grid).size full
                      (notClosedEarly
                        (traceTiles grid)
                        (chainEnds known)
                        a
                        tile
                        shape
                        length
                        none
                        aTile
                        aLoop
                        arithmetic).impossible)
                | Inr nothing => nothing.impossible
        | Some (OpenAt gap side length) =>
          match otherWay: follow store.value (chainEnds known) tile tile shape.ends.other (traceTiles grid) with
            | Some (OpenAt otherGap otherSide otherLength) =>
              match joined: Shape.joining side otherSide with
                | Some closing =>
                  match sameGap: gap == otherGap with
                    | True =>
                      match inPocket: gap ∈ pocket with
                        | True =>
                          match short: length + otherLength + 2 < (traceTiles grid).size with
                            | True =>
                              match inTile with
                                | Inl same =>
                                  rewrite <- same then
                                    (_ value got =>
                                      match isClosing: (Set.singleton closing).contains value with
                                        | False => byComputing
                                        | True =>
                                          let isValue: value = closing := (inSingleton value closing).forward isClosing
                                          let gotGap: a.get gap = Some closing := rewrite <- isValue then got
                                          let gapIs: gap = otherGap := DecEq.sound sameGap
                                          let otherWayGap: follow store.value
                                            (chainEnds known)
                                            tile
                                            tile
                                            shape.ends.other
                                            (traceTiles grid)
                                            = Some (OpenAt gap otherSide otherLength) :=
                                            rewrite gapIs then otherWay
                                          let gapOut := knownMissing grid known gap (inOpen gap inPocket)
                                          let (connectsSide, connectsOther) :=
                                            joiningConnects side otherSide closing joined
                                          let gapShape := aIn gap closing gotGap
                                          let (oneLoop, differ) :=
                                            loopThroughGap
                                              (known.union a)
                                              known
                                              store.value
                                              tile
                                              gap
                                              shape
                                              closing
                                              shape.ends.one
                                              shape.ends.other
                                              side
                                              otherSide
                                              length
                                              otherLength
                                              (traceTiles grid)
                                              (traceTiles grid)
                                              (traceTiles grid)
                                              knownIn
                                              shapeIn
                                              gapOut
                                              inside
                                              settled
                                              (otherEndOfOne shape)
                                              gapShape
                                              connectsSide
                                              connectsOther
                                              oneWay
                                              otherWayGap
                                          let closesAt :=
                                            (length: Nat)
                                                (plain: follow
                                                  (known.union a).get
                                                  Map.empty
                                                  gap
                                                  gap
                                                  closing.ends.one
                                                  (traceTiles grid)
                                                  = Some (Loop length)) (shorter: length < (traceTiles grid).size) =>
                                              notClosedEarly
                                                (traceTiles grid)
                                                (chainEnds known)
                                                a
                                                gap
                                                closing
                                                length
                                                none
                                                gotGap
                                                (plainChained
                                                  (known.union a)
                                                  known
                                                  a
                                                  gap
                                                  gap
                                                  closing.ends.one
                                                  (traceTiles grid)
                                                  (traceTiles grid)
                                                  length
                                                  knownIn
                                                  aIn
                                                  (Map.getUnionElim known a)
                                                  gapOut
                                                  (Inr gapOut)
                                                  (Set.subsetRefl (traceTiles grid))
                                                  plain)
                                                shorter
                                          match twoEnds closing side otherSide closing.ends.one connectsSide
                                              connectsOther differ
                                              (endsOneConnects closing) with
                                            | Inl isSide =>
                                              (closesAt
                                                (otherLength + 1 + 1 + length)
                                                (rewrite isSide then oneLoop)
                                                arithmetic).impossible
                                            | Inr isOther =>
                                              let (otherLoop, _) :=
                                                loopThroughGap
                                                  (known.union a)
                                                  known
                                                  store.value
                                                  tile
                                                  gap
                                                  shape
                                                  closing
                                                  shape.ends.other
                                                  shape.ends.one
                                                  otherSide
                                                  side
                                                  otherLength
                                                  length
                                                  (traceTiles grid)
                                                  (traceTiles grid)
                                                  (traceTiles grid)
                                                  knownIn
                                                  shapeIn
                                                  gapOut
                                                  inside
                                                  settled
                                                  (otherEndOfOther shape)
                                                  gapShape
                                                  connectsOther
                                                  connectsSide
                                                  otherWayGap
                                                  oneWay
                                              (closesAt
                                                (length + 1 + 1 + otherLength)
                                                (rewrite isOther then otherLoop)
                                                arithmetic).impossible)
                                | Inr nothing => nothing.impossible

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
  match member with
    | Inl same =>
      rewrite <- same then
        lawfulOverOfPermits _ pocket _ (store changed a _ over admits held q inPrunings =>
          let (tile, _, inTile) := List.anyMember _ _ (List.memFlatMapElim _ q changed.toList inPrunings)
          earlyPermits grid known shapes pocket store a tile q loop within inOpen over admits held inTile)
    | Inr nothing => nothing.impossible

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
              Void.impossible (Nat.lessIrrefl shapes.size (rewrite same, tiles, Map.keySetSize shapes at lt then lt)))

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
    Settled grid (settleRound (Board.ofGrid grid) (traceTiles grid) known ((Board.ofGrid grid).openTiles known)) :=
  let board := Board.ofGrid grid
  let open := board.openTiles known
  let next := settleRound board (traceTiles grid) known open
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

--| An `if` whose condition is false runs its `else`: stated for any condition, so that
--| `settleSome` needn't rewrite inside its large goal.
theorem ifFalse ∀ (c: Bool)
    (no: c = False)
    (x: b) (y: () → {Fail} b):
    Fail.toResult (() => if c then x else y ()) = Fail.toResult y :=
  rewrite no

--| With tiles still open, a round of settling runs.
theorem settleSome ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = False):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() =>
        let settled := settleRound board loopTiles known (board.openTiles known)
        if (board.openTiles settled).size < (board.openTiles known).size then board.settlePockets loopTiles settled
        else board.searchRest loopTiles known (chainEnds known) (board.openTiles known)) :=
  rewrite Board.settlePockets.unfold board loopTiles known then
    ifFalse (board.openTiles known).isEmpty empty known (() =>
      let settled := settleRound board loopTiles known (board.openTiles known)
      if (board.openTiles settled).size < (board.openTiles known).size then board.settlePockets loopTiles settled
      else board.searchRest loopTiles known (chainEnds known) (board.openTiles known))

theorem settleProgress ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = False)
    (less: (board.openTiles (settleRound board loopTiles known (board.openTiles known))).size
      < (board.openTiles known).size):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() =>
        board.settlePockets loopTiles (settleRound board loopTiles known (board.openTiles known))) :=
  let settled := settleRound board loopTiles known (board.openTiles known)
  rewrite settleSome board loopTiles known empty then
    ifLess _ _ less (() => board.settlePockets loopTiles settled) (() =>
      board.searchRest loopTiles known (chainEnds known) (board.openTiles known))

theorem settleStuck ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (board.openTiles known).isEmpty = False)
    (more: ¬((board.openTiles (settleRound board loopTiles known (board.openTiles known))).size
      < (board.openTiles known).size)):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() => board.searchRest loopTiles known (chainEnds known) (board.openTiles known)) :=
  let settled := settleRound board loopTiles known (board.openTiles known)
  rewrite settleSome board loopTiles known empty then
    ifNotLess _ _ more (() => board.settlePockets loopTiles settled) (() =>
      board.searchRest loopTiles known (chainEnds known) (board.openTiles known))

theorem boolCases ∀ (b: Bool): b = True ∨ b = False := cases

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
          match Map.getUnionElim known rest position shape got with
            | Inl before => settled.held position (Map.containsOfGet known position shape before)
            | Inr there =>
              let inside :=
                completionWithin grid known rest open position solution (Map.containsOfGet rest position shape there)
              ((openMeans grid known position).forward inside).left,
        kept = position shape own got traced =>
          match Map.getUnionElim known rest position shape got with
            | Inl before => settled.kept position shape own before traced
            | Inr there =>
              candidateKept grid position shape own
                (completionCandidate grid known rest open position shape solution there)
                traced,
        inEveryLoop = other loop position shape got =>
          match Map.getUnionElim known rest position shape got with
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
                | Inr none => cases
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
            (rewrite Map.getUnion known position rest, Map.getNoneOfNotMem known position inKnown, got)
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
  let next := settleRound board (traceTiles grid) known (board.openTiles known)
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
        (Map.getNoneOfNotMem shapes position (inShapes =>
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
              (Map.getNoneOfNotMem shapes position (inShapes =>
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
    solution.left position
      ((openMeans grid known position).backward (holds, Map.notMemOfGetNone known position unsettled))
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
          Option.someInjective (Eq.trans (Map.getUnionLeft known rest position settledAs k).flipped got)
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
                (
                  neighbour,
                  other,
                  step,
                  Map.getUnionLeft known rest neighbour other (rewrite <- sameThere then kn),
                  back
                )
              | None =>
                let holds := (covers neighbour).forward (Map.containsOfGet shapes neighbour other gotThere)
                let (completed, gotRest) := found neighbour kn holds
                let agrees := theirs neighbour completed step gotRest
                (
                  neighbour,
                  completed,
                  step,
                  Map.getUnionRight known rest neighbour completed kn gotRest,
                  agrees.backward (rewrite oppositeOpposite direction then connects)
                ),
          backward = (neighbour, other, step, gotThere, back) =>
            match Map.getUnionElim known rest neighbour other gotThere with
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
        let gotRest: rest.get position = Some shape := match Map.getUnionElim known rest position shape got with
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
                Map.getUnionLeft known rest neighbour other kn,
                (towardsKnown neighbour other step kn).forward connects
              )
              | None =>
                let (other, rn) := found neighbour kn holds
                (
                  neighbour,
                  other,
                  step,
                  Map.getUnionRight known rest neighbour other kn rn,
                  (towardsRest neighbour other step rn).forward connects
                ),
          backward = (neighbour, other, step, gotThere, back) =>
            match Map.getUnionElim known rest neighbour other gotThere with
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
          match Map.getUnionElim known rest position shape got with
            | Inl kn => settled.held position (Map.containsOfGet known position shape kn)
            | Inr rn =>
              ((openMeans grid known position).forward
                (completionWithin grid known rest open position solution
                  (Map.containsOfGet rest position shape rn))).left,
        backward = holds =>
          match k: known.get position with
            | Some shape => Map.containsOfGet merged position shape (Map.getUnionLeft known rest position shape k)
            | None =>
              let (shape, got, _) :=
                solution.left position
                  ((openMeans grid known position).backward (holds, Map.notMemOfGetNone known position k))
              Map.containsOfGet merged position shape (Map.getUnionRight known rest position shape k got)
      },
    position own traced =>
      match k: known.get position with
        | Some shape =>
          let same := settled.kept position shape own k traced
          Map.getUnionLeft known rest position own (rewrite <- same then k)
        | None =>
          let inOpen :=
            (openMeans grid known position).backward (Inr (own, traced), Map.notMemOfGetNone known position k)
          let (shape, got, _) := solution.left position inOpen
          let same :=
            candidateKept grid position shape own
              (completionCandidate grid known rest open position shape solution got)
              traced
          Map.getUnionRight known rest position own k (rewrite <- same then got)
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
  let found := Map.getUnionRight known rest start startsAs startOut gotRest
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
      (Map.getUnionLeft known rest)
      (position shape got => Map.getUnionRight known rest position shape (fromRest position shape got) got)
      (Map.getUnionElim known rest)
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
        rewrite Set.sizeOneOnly restSet start position one startLeft left then
          Relation.reachesRefl (Linked merged) start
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
  let next := settleRound board (traceTiles grid) known (board.openTiles known)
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
      | None => Map.getNoneOfNotMem other position (inOther =>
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
