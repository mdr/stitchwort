--| Part 2 against the spec: `solvePart2` answers with the print time of the board's only single-loop
--| repair, and answers whenever there is exactly one.

namespace Aoc.Year2026.Day09.Proofs.Part2
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Year2026.Day09.Proofs (candidateIff, deducedIff, printTimeMeans, problemLawful, repairSolution, variablesIff)
import Aoc.Year2026.Day09.Proofs.Loop (isSingleLoopMeans)
import Aoc.Year2026.Day09.Proofs.Parse (parseComplete, parseSketched)
import Aoc.Common (Direction, Grid, Position, directions)
import Aoc.Common (
  Among,
  Complete,
  Completeness,
  Constraint,
  ConstraintProblem,
  Deduced,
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
  match u: (found.map (completion => completion.get tile)).unique with
    | [Some settled] =>
      let pair: (tile, settled) = (position, shape) := Option.someInjective picked
      let tileIs: tile = position := Eq.cong Pair.fst pair
      let shapeIs: settled = shape := Eq.cong Pair.snd pair
      rewrite <- tileIs, <- shapeIs then
        (
          (Set.memToList pocket tile).forward listed,
          List.memMapElim
            (completion => completion.get tile)
            (Some settled)
            found
            ((List.memUnique (Some settled) _).forward (rewrite u then Inl byComputing)),
          completion member =>
            let there :=
              (List.memUnique (completion.get tile) (found.map (completion => completion.get tile))).backward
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
        | Unbounded _ _ => Void.impossible inAgreed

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

--| What `settlePockets` answers is settled and covers every tile that holds a trace.
theorem settleSound ∀ (grid: Grid Tile) (known result: Map Position Shape)
    (settled: Settled grid known)
    (ran: Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known) = Ok result):
    Settled grid result ∧ ∀ (position: Position) => HoldsTrace grid position → position ∈ result :=
  ?

--| Starting from traces of the only single-loop repair, `settlePockets` answers with that repair.
theorem settleAnswers ∀ (grid: Grid Tile) (known shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes)
    (held: ∀ (position ∈ known) => HoldsTrace grid position)
    (within: Within known shapes):
    Fail.toResult (() => (Board.ofGrid grid).settlePockets (traceTiles grid) known) = Ok shapes :=
  ?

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
            )
          | False => Void.impossible (Result.errNotOk answered))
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
