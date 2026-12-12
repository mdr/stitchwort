--| Day 9's code against its spec (`Spec/Spec.sw`). Draft: the statements are settled for review, the
--| proofs are open (`?`).

namespace Aoc.Year2026.Day09.Proofs
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Year2026.Day09.Proofs.Parse (parseComplete, parseSketched)
import Aoc.Common (Direction, Grid, Position)
import Aoc.Common (Absent, Among, Constraint, ConstraintProblem, Propagator, Store, Within)
import Aoc.Common.Proofs (..)
import Aoc.Common.Proofs.Consistency (..)
import Aoc.Year2026.Day09.Spec (Agrees)
import Std (Bool, DecEq, Eq, Fail, Iff, List, Map, Nat, Option, Relation, Result, Set, Text, Void)

-- Layer 1: the shapes

theorem connectsMeans ∀ (shape: Shape) (direction: Direction):
    shape.connects direction = True ↔ Connects shape direction :=
  cases

theorem otherEndSome ∀ (shape: Shape) (arrivedFrom onward: Direction):
    shape.otherEnd arrivedFrom = Some onward
      ↔ Connects shape arrivedFrom ∧ Connects shape onward ∧ arrivedFrom ≠ onward :=
  cases

theorem joiningConnects ∀ (from to: Direction) (shape: Shape)
    (joined: Shape.joining from to = Some shape):
    Connects shape from ∧ Connects shape to :=
  cases

--| For two different directions, the one shape that connects both.
theorem joiningMeans ∀ (from to: Direction) (shape: Shape)
    (different: from ≠ to):
    Shape.joining from to = Some shape ↔ Connects shape from ∧ Connects shape to :=
  cases

theorem printTimeMeans ∀ (shapes: Map Position Shape): totalPrintTime shapes = printTime shapes := byComputing

-- Layer 2: part 1

--| What a repair leaves possible at each tile: its own shape there, if it has one.
def repairPossible (shapes: Map Position Shape) (position: Position): Set Shape :=
  Shape.all.filter (shape => shapes.get position == Some shape)

theorem inShapeAll ∀ (shape: Shape): shape ∈ Shape.all := cases

theorem repairPossibleGet ∀ (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (member: shape ∈ repairPossible shapes position):
    shapes.get position = Some shape :=
  DecEq.sound
    ((Set.containsFilterIff Shape.all shape (shape => shapes.get position == Some shape)).forward member).right

theorem getRepairPossible ∀ (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (found: shapes.get position = Some shape):
    shape ∈ repairPossible shapes position :=
  (Set.containsFilterIff Shape.all shape (shape => shapes.get position == Some shape)).backward
    (Both (inShapeAll shape) (rewrite found then DecEq.refl (Some shape)))

--| Towards each direction, a repaired trace either agrees with the repair's shape next door, or
--| connects nowhere where no trace is.
theorem repairSide ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (covers: ∀ (position: Position) => position ∈ shapes ↔ HoldsTrace grid position)
    (joined: Joined shapes)
    (position: Position) (shape: Shape) (direction: Direction)
    (found: shapes.get position = Some shape):
    (∃ (neighbour: Position) (other: Shape) => position.step direction = Some neighbour
      ∧ other ∈ repairPossible shapes neighbour
      ∧ Agrees shape other direction)
      ∨ (¬Connects shape direction
        ∧ ∀ (neighbour: Position) => position.step direction = Some neighbour → ¬HoldsTrace grid neighbour) :=
  let towards := joined position shape direction found
  match stepped: position.step direction with
    | None => Inr (
      connects =>
        match towards.forward connects with
          | Witness neighbour (Witness other (Both step rest)) => cases,
      neighbour step holds => cases
    )
    | Some neighbour =>
      match there: shapes.get neighbour with
        | Some other => Inl (
          neighbour,
          other,
          byComputing,
          getRepairPossible shapes neighbour other there,
          {
            forward = connects =>
              match towards.forward connects with
                | Witness found2 (Witness other2 (Both step2 (Both get2 back))) =>
                  let same := Option.someInjective step2
                  let sameShape: other = other2 :=
                    Option.someInjective (Eq.trans there.flipped (rewrite same then get2))
                  rewrite sameShape then back,
            backward = back => towards.backward (neighbour, other, stepped, there, back)
          }
        )
        | None => Inr (
          connects =>
            match towards.forward connects with
              | Witness found2 (Witness other2 (Both step2 (Both get2 back))) =>
                let same := Option.someInjective step2
                let clash: shapes.get neighbour = Some other2 := rewrite same then get2
                rewrite there at clash then cases,
          neighbour2 step2 holds =>
            let member := (covers neighbour2).backward holds
            let same := Option.someInjective step2
            rewrite <- same, there at member then cases
        )

--| A valid repair's own shapes are never ruled out.
theorem repairSupported ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (covers: ∀ (position: Position) => position ∈ shapes ↔ HoldsTrace grid position)
    (keeps: ∀ (position: Position) (shape: Shape) => grid.at position = Some (Trace shape)
      → shapes.get position = Some shape)
    (joined: Joined shapes):
    Supported grid (repairPossible shapes) :=
  position shape member =>
    let found := repairPossibleGet shapes position shape member
    (
      (covers position).forward (Map.containsOfGet shapes position shape found),
      kept given => Option.someInjective (Eq.trans found.flipped (keeps position kept given)),
      direction => repairSide grid shapes covers joined position shape direction found
    )

--| A deduced shape is the shape in every valid repair: the local reasoning never rules out the
--| repair's own shapes.
theorem deducedInEveryRepair ∀ (grid: Grid Tile) (shapes: Map Position Shape) (position: Position) (shape: Shape)
    (valid: ValidRepair grid shapes)
    (deduced: Deduced grid position shape):
    shapes.get position = Some shape :=
  match valid with
    | (Both covers keeps, joined) =>
      match deduced with
        | (Witness possible (Both supported member), only) =>
          let holds := (supported position shape member).left
          match Map.getOfContains shapes position ((covers position).backward holds) with
            | Witness own found =>
              let ownPossible: Possible grid position own := (
                repairPossible shapes,
                repairSupported grid shapes covers keeps joined,
                getRepairPossible shapes position own found
              )
              rewrite <- only own ownPossible then found

-- Part 1's constraint problem in the spec's words: its variables are the tiles that hold a trace,
-- each starts with the shapes whose ends all lead to such tiles (an undamaged trace only its own),
-- and its links, each a `full` one between neighbours, say that two shapes agree.

theorem holdsTraceIff ∀ (grid: Grid Tile) (position: Position):
    HoldsTrace grid position ↔ ∃ (tile: Tile) => grid.at position = Some tile ∧ tile.isUnobstructed = True :=
  {
    forward = match
      | Inl damaged => (Damaged, damaged, byComputing)
      | Inr (shape, traced) => (Trace shape, traced, byComputing),
    backward = (tile, found, unobstructed) =>
      match tile with
        | Damaged => Inl found
        | Trace shape => Inr (shape, found)
  }

theorem isUnobstructedIff ∀ (grid: Grid Tile) (position: Position):
    (Board.ofGrid grid).isUnobstructed position = True ↔ HoldsTrace grid position :=
  let read: (Board.ofGrid grid).isUnobstructed position = (grid.at position).any (.isUnobstructed) :=
    rewrite lookupAt grid position
  rewrite read then
    {
      forward = unobstructed =>
        (holdsTraceIff grid position).backward
          (match found: grid.at position with | Some tile => (tile, byComputing, unobstructed)),
      backward = holds =>
        let (tile, found, unobstructed) := (holdsTraceIff grid position).forward holds
        rewrite found then unobstructed
    }

theorem variablesIff ∀ (grid: Grid Tile) (position: Position):
    position ∈ (Board.ofGrid grid).asConstraintProblem.variables ↔ HoldsTrace grid position :=
  calc (position ∈ (Board.ofGrid grid).asConstraintProblem.variables)
    _ ↔ (position ∈ grid.positionsWhere (.isUnobstructed)) := Set.containsFromListIff _ position
    _ ↔ (∃ (tile: Tile) => grid.at position = Some tile ∧ tile.isUnobstructed = True) :=
      memGridPositionsWhere grid _ position
    _ ↔ (HoldsTrace grid position) := Iff.symm (holdsTraceIff grid position)

theorem valuesOf ∀ (grid: Grid Tile) (position: Position)
    (member: position ∈ (Board.ofGrid grid).asConstraintProblem.variables):
    (Board.ofGrid grid).asConstraintProblem.values position = Among ((Board.ofGrid grid).getCandidateShapes position) :=
  rewrite Map.getFromKeys
        (Board.ofGrid grid).unobstructedPositions.toSet
        (Board.ofGrid grid).getCandidateShapes
        position,
      member

theorem neighbourIff ∀ (grid: Grid Tile) (position: Position) (direction: Direction):
    ((Board.ofGrid grid).findUnobstructedNeighbour position direction).isSome = True
      ↔ ∃ (neighbour: Position) => position.step direction = Some neighbour ∧ HoldsTrace grid neighbour :=
  match stepped: position.step direction with
    | None => {
      forward = none => cases,
      backward = (neighbour, step, _) => Void.impossible (Option.noneNotSome neighbour step)
    }
    | Some neighbour =>
      match u: (Board.ofGrid grid).isUnobstructed neighbour with
        | True => {
          forward = _ => (neighbour, byComputing, (isUnobstructedIff grid neighbour).forward u),
          backward = _ => byComputing
        }
        | False => {
          forward = none => cases,
          backward = (other, step, holds) =>
            let same: neighbour = other := Option.someInjective step
            let unobstructed := (isUnobstructedIff grid neighbour).backward (rewrite same then holds)
            Void.impossible (Bool.falseNotTrue (Eq.trans u.flipped unobstructed))
        }

theorem inSingleton ∀ (shape kept: Shape): shape ∈ Set.singleton kept ↔ shape = kept := cases

theorem connectsEnds ∀ (shape: Shape) (direction: Direction):
    Connects shape direction ↔ direction = shape.ends.one ∨ direction = shape.ends.other :=
  cases

--| The shapes a tile starts with: an undamaged trace keeps its own, and every end of the shape leads
--| to a tile that holds a trace.
theorem candidateIff ∀ (grid: Grid Tile) (position: Position) (shape: Shape):
    shape ∈ (Board.ofGrid grid).getCandidateShapes position
      ↔ (∀ (kept: Shape) => grid.at position = Some (Trace kept) → shape = kept)
        ∧ ∀ (direction: Direction) => Connects shape direction
          → ∃ (neighbour: Position) => position.step direction = Some neighbour ∧ HoldsTrace grid neighbour :=
  let board := Board.ofGrid grid
  let fits := (candidate: Shape) =>
    candidate.ends.toList.all (direction => (board.findUnobstructedNeighbour position direction).isSome)
  let start: Set Shape := match board.tileAt position with
    | Some (Trace own) => Set.singleton own
    | _ => Shape.all
  let reads: board.getCandidateShapes position = start.filter fits := byComputing
  let looked: board.tileAt position = grid.at position := lookupAt grid position
  rewrite reads then
    {
      forward = member =>
        let (inStart, fitsShape) := (Set.containsFilterIff start shape fits).forward member
        (
          kept found =>
            let inOwn: shape ∈ Set.singleton kept := rewrite looked, found at inStart then inStart
            (inSingleton shape kept).forward inOwn,
          direction connects =>
            let listed: direction ∈ shape.ends.toList := match (connectsEnds shape direction).forward connects with
              | Inl one => Inl one.flipped
              | Inr other => Inr (Inl other.flipped)
            (neighbourIff grid position direction).forward
              ((List.allReads shape.ends.toList (direction =>
                    (board.findUnobstructedNeighbour position direction).isSome)).forward fitsShape direction listed)
        ),
      backward = (keeps, leads) =>
        let inStart: shape ∈ start :=
          rewrite looked then
            match found: grid.at position with
              | Some (Trace own) => (inSingleton shape own).backward (keeps own found)
              | Some Damaged | Some Obstruction | None => inShapeAll shape
        let leadsAll := (direction: Direction) (listed: direction ∈ shape.ends.toList) =>
          let connects: Connects shape direction :=
            (connectsEnds shape direction).backward
              (match listed with
                | Inl one => Inl one.flipped
                | Inr (Inl other) => Inr other.flipped
                | Inr (Inr none) => Void.impossible none)
          (neighbourIff grid position direction).backward (leads direction connects)
        let fitsShape: fits shape = True :=
          (List.allReads shape.ends.toList (direction =>
                (board.findUnobstructedNeighbour position direction).isSome)).backward leadsAll
        (Set.containsFilterIff start shape fits).backward (inStart, fitsShape)
    }

--| Every link joins a tile that holds a trace to a neighbour that holds one.
theorem constraintOf ∀ (grid: Grid Tile) (c: Constraint Position Shape)
    (member: c ∈ (Board.ofGrid grid).asConstraintProblem.constraints):
    ∃ (position neighbour: Position) (direction: Direction) => position.step direction = Some neighbour
      ∧ HoldsTrace grid position
      ∧ HoldsTrace grid neighbour
      ∧ c = makeConnectivityConstraint position neighbour direction :=
  let board := Board.ofGrid grid
  let (position, listed, inLinks) := (List.memFlatMap (linksWithin board.isUnobstructed) c _).forward member
  let holds: HoldsTrace grid position :=
    (holdsTraceIff grid position).backward ((memGridPositionsWhere grid _ position).forward listed)
  let link := (direction: Direction) =>
    position.step direction
      |> .filter board.isUnobstructed
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction)
  let (direction, _, made) := (List.memFilterMap link c [Right, Down]).forward inLinks
  match stepped: position.step direction with
    | Some neighbour =>
      match u: board.isUnobstructed neighbour with
        | True => (
          position,
          neighbour,
          direction,
          byComputing,
          holds,
          (isUnobstructedIff grid neighbour).forward u,
          (Option.someInjective made).flipped
        )

--| Each tile that holds a trace is linked to its right and lower neighbours that hold one.
theorem constraintIn ∀ (grid: Grid Tile) (position neighbour: Position) (direction: Direction)
    (forward: direction = Right ∨ direction = Down)
    (stepped: position.step direction = Some neighbour)
    (holds: HoldsTrace grid position)
    (holdsThere: HoldsTrace grid neighbour):
    makeConnectivityConstraint position neighbour direction ∈ (Board.ofGrid grid).asConstraintProblem.constraints :=
  let board := Board.ofGrid grid
  let listed: position ∈ board.unobstructedPositions :=
    (memGridPositionsWhere grid _ position).backward ((holdsTraceIff grid position).forward holds)
  let unobstructed := (isUnobstructedIff grid neighbour).backward holdsThere
  let inDirections: direction ∈ [Right, Down] := match forward with
    | Inl right => Inl right.flipped
    | Inr down => Inr (Inl down.flipped)
  let link := (direction: Direction) =>
    position.step direction
      |> .filter board.isUnobstructed
      |> .map (neighbour => makeConnectivityConstraint position neighbour direction)
  let linked: link direction = Some (makeConnectivityConstraint position neighbour direction) :=
    rewrite stepped, unobstructed
  let inLinks: makeConnectivityConstraint position neighbour direction ∈ linksWithin board.isUnobstructed position :=
    List.memFilterMapIntro link direction _ [Right, Down] inDirections linked
  List.memFlatMapIntro (linksWithin board.isUnobstructed) position _ board.unobstructedPositions listed inLinks

theorem boolEqIff ∀ (a b: Bool): (a == b) = True ↔ (a = True ↔ b = True) := cases

--| Two shapes meet across a link exactly when they agree.
theorem meetsIff ∀ (mine theirs: Shape) (direction: Direction):
    mine.meets theirs direction = True ↔ Agrees mine theirs direction :=
  let one := connectsMeans mine direction
  let two := connectsMeans theirs direction.opposite
  let same := boolEqIff (mine.connects direction) (theirs.connects direction.opposite)
  {
    forward = meets =>
      let both := same.forward meets
      {
        forward = connects => two.forward (both.forward (one.backward connects)),
        backward = connects => one.forward (both.backward (two.backward connects))
      },
    backward = agrees =>
      same.backward {
        forward = connects => two.backward (agrees.forward (one.forward connects)),
        backward = connects => one.backward (agrees.backward (two.forward connects))
      }
  }

--| Agreeing is the same seen from either tile.
theorem agreesFlip ∀ (mine theirs: Shape) (direction: Direction):
    Agrees mine theirs direction ↔ Agrees theirs mine direction.opposite :=
  let back: direction.opposite.opposite = direction := oppositeOpposite direction
  rewrite back then
    {
      forward = agrees => { forward = agrees.backward, backward = agrees.forward },
      backward = agrees => { forward = agrees.backward, backward = agrees.forward }
    }

--| Shapes still possible next door support each other across the link between them.
theorem supportedAcross ∀ (grid: Grid Tile) (possible: Position → Set Shape)
    (position neighbour: Position) (direction: Direction)
    (supported: Supported grid possible)
    (stepped: position.step direction = Some neighbour)
    (holds: HoldsTrace grid position)
    (holdsThere: HoldsTrace grid neighbour):
    SupportedAcross possible position neighbour (mine theirs => mine.meets theirs direction) :=
  (
    one inPossible =>
      let (_, _, sides) := supported position one inPossible
      match sides direction with
        | Inl (found, other, step, otherPossible, agrees) =>
          let same: neighbour = found := Option.someInjective (Eq.trans stepped.flipped step)
          (other, rewrite same then otherPossible, (meetsIff one other direction).backward agrees)
        | Inr (_, nothing) => Void.impossible (nothing neighbour stepped holdsThere),
    other inPossible =>
      let (_, _, sides) := supported neighbour other inPossible
      let back := stepOpposite position direction neighbour stepped
      match sides direction.opposite with
        | Inl (found, one, step, onePossible, agrees) =>
          let same: position = found := Option.someInjective (Eq.trans back.flipped step)
          (
            one,
            rewrite same then onePossible,
            (meetsIff one other direction).backward ((agreesFlip one other direction).backward agrees)
          )
        | Inr (_, nothing) => Void.impossible (nothing position back holds)
  )

--| Shapes still possible are among the shapes each tile starts with.
theorem supportedContained ∀ (grid: Grid Tile) (possible: Position → Set Shape)
    (supported: Supported grid possible):
    (Board.ofGrid grid).asConstraintProblem.store.Contains possible :=
  position shape inPossible =>
    let (holds, kept, sides) := supported position shape inPossible
    let member := (variablesIff grid position).backward holds
    let leads: ∀ (direction: Direction) => Connects shape direction
      → ∃ (neighbour: Position) => position.step direction = Some neighbour ∧ HoldsTrace grid neighbour :=
      direction connects =>
        match sides direction with
          | Inl (neighbour, other, step, otherPossible, _) =>
            (neighbour, step, (supported neighbour other otherPossible).left)
          | Inr (notConnects, _) => Void.impossible (notConnects connects)
    let candidate := (candidateIff grid position shape).backward (kept, leads)
    ((Board.ofGrid grid).asConstraintProblem.storeAllows position shape member).backward (all among =>
      let same := amongInjective (Eq.trans among.flipped (valuesOf grid position member))
      rewrite same then candidate)

--| Every propagator of part 1's problem spares shapes still possible: each is the `full` one of a
--| link, across which they support each other.
theorem supportedSpared ∀ (grid: Grid Tile) (possible: Position → Set Shape)
    (supported: Supported grid possible):
    (Board.ofGrid grid).asConstraintProblem.Spares possible :=
  c p inConstraints inPropagators =>
    let (position, neighbour, direction, stepped, holds, holdsThere, made) := constraintOf grid c inConstraints
    let related := (mine theirs: Shape) => mine.meets theirs direction
    let isFull: Propagator.full position neighbour related = p :=
      match (rewrite made at inPropagators then inPropagators) with
        | Inl same => same
        | Inr none => Void.impossible none
    rewrite <- isFull then
      Propagator.fullSpares position neighbour related possible
        (supportedAcross grid possible position neighbour direction supported stepped holds holdsThere)

--| The shapes a store leaves a tile.
def shapesLeft (store: Store Position Shape) (position: Position): Set Shape :=
  (store.candidates position).getOrElse Set.empty

--| Where propagation ends, a tile that holds a trace has some of the shapes it started with, and
--| any other tile none.
theorem finalCell ∀ (grid: Grid Tile) (final: Store Position Shape)
    (position: Position) (shrinks: final.Shrinks (Board.ofGrid grid).asConstraintProblem.store):
    (HoldsTrace grid position
      ∧ ∃ (left: Set Shape) => final.cell position = Within left
        ∧ left ⊆ (Board.ofGrid grid).getCandidateShapes position)
      ∨ ¬HoldsTrace grid position ∧ final.cell position = Absent :=
  let problem := (Board.ofGrid grid).asConstraintProblem
  if member: position ∈ problem.variables then
    let start: problem.store.cell position = Within ((Board.ofGrid grid).getCandidateShapes position) :=
      rewrite problem.storeCellMember position member, valuesOf grid position member
    Inl ((variablesIff grid position).forward member, shrinks.left position _ start)
  else
    Inr (
      holds => member ((variablesIff grid position).backward holds),
      shrinks.right position (problem.storeCellOther position member)
    )

--| Each shape left at a tile agrees with one left next door: the link between them, whichever tile
--| it starts from, is arc consistent where propagation ends.
theorem sideAgrees ∀ (grid: Grid Tile) (known: Map Position Shape) (final: Store Position Shape)
    (position neighbour: Position) (direction: Direction) (shape: Shape) (left nearby: Set Shape)
    (run: Propagated Position Shape (Board.ofGrid grid).asConstraintProblem known final)
    (stepped: position.step direction = Some neighbour)
    (holds: HoldsTrace grid position)
    (holdsThere: HoldsTrace grid neighbour)
    (found: final.cell position = Within left)
    (foundThere: final.cell neighbour = Within nearby)
    (inLeft: shape ∈ left):
    ∃ (other ∈ nearby) => Agrees shape other direction :=
  let here: final.candidates position = Some left := rewrite found
  let there: final.candidates neighbour = Some nearby := rewrite foundThere
  let forwardLink: (direction = Right ∨ direction = Down) → ∃ (other ∈ nearby) => Agrees shape other direction :=
    forward =>
      let link := constraintIn grid position neighbour direction forward stepped holds holdsThere
      let consistent :=
        run.linksConsistent _ position neighbour
          (mine theirs => mine.meets theirs direction)
          link
          (Inl byComputing)
          (Inl byComputing)
          (Inr (Inl byComputing))
      let (other, otherIn, meets) := (consistent left nearby here there).left shape inLeft
      (other, otherIn, (meetsIff shape other direction).forward meets)
  let backwardLink: (direction.opposite = Right ∨ direction.opposite = Down)
    → ∃ (other ∈ nearby) => Agrees shape other direction :=
    backward =>
      let back := stepOpposite position direction neighbour stepped
      let link := constraintIn grid neighbour position direction.opposite backward back holdsThere holds
      let consistent :=
        run.linksConsistent _ neighbour position
          (mine theirs => mine.meets theirs direction.opposite)
          link
          (Inl byComputing)
          (Inl byComputing)
          (Inr (Inl byComputing))
      let (other, otherIn, meets) := (consistent nearby left there here).right shape inLeft
      (
        other,
        otherIn,
        (agreesFlip shape other direction).backward ((meetsIff other shape direction.opposite).forward meets)
      )
  match direction with
    | Right => forwardLink (Inl byComputing)
    | Down => forwardLink (Inr byComputing)
    | Up => backwardLink (Inr byComputing)
    | Left => backwardLink (Inl byComputing)

--| The shapes left where `deduce` ends are never ruled out: each is among the shapes its tile
--| started with, and towards each direction it agrees with a shape left next door, or connects
--| nowhere where no trace is.
theorem leftSupported ∀ (grid: Grid Tile) (known: Map Position Shape) (final: Store Position Shape)
    (run: Propagated Position Shape (Board.ofGrid grid).asConstraintProblem known final):
    Supported grid (shapesLeft final) :=
  position shape inLeft =>
    match finalCell grid final position run.shrinks with
      | Inr (_, absent) => Void.impossible (rewrite absent at inLeft then cases)
      | Inl (holds, (left, found, within)) =>
        let inLeftSet: shape ∈ left := rewrite found at inLeft then inLeft
        let (kept, leads) := (candidateIff grid position shape).forward (within shape inLeftSet)
        (
          holds,
          kept,
          direction =>
            match stepped: position.step direction with
              | None => Inr (
                connects =>
                  let (neighbour, step, _) := leads direction connects
                  Option.noneNotSome neighbour (Eq.trans stepped.flipped step),
                neighbour step _ => Option.noneNotSome neighbour step
              )
              | Some neighbour =>
                match u: (Board.ofGrid grid).isUnobstructed neighbour with
                  | True =>
                    let holdsThere := (isUnobstructedIff grid neighbour).forward u
                    match finalCell grid final neighbour run.shrinks with
                      | Inr (notHolds, _) => Void.impossible (notHolds holdsThere)
                      | Inl (_, (nearby, foundThere, _)) =>
                        let (other, otherIn, agrees) :=
                          sideAgrees grid known final position neighbour direction shape left nearby run stepped holds
                              holdsThere found foundThere inLeftSet
                        Inl (neighbour, other, byComputing, rewrite foundThere then otherIn, agrees)
                  | False =>
                    let notHolds: ¬HoldsTrace grid neighbour := holdsThere =>
                      Bool.falseNotTrue (Eq.trans u.flipped ((isUnobstructedIff grid neighbour).backward holdsThere))
                    Inr (
                      connects =>
                        let (other, step, holdsOther) := leads direction connects
                        let same: neighbour = other := Option.someInjective (Eq.trans stepped.flipped step)
                        notHolds (rewrite same then holdsOther),
                      other step holdsOther =>
                        let same: neighbour = other := Option.someInjective step
                        notHolds (rewrite same then holdsOther)
                    )
        )

--| The shapes left where `deduce` ends are the shapes possible: they support each other across
--| every link, since each link is arc consistent there, and every family of shapes still possible
--| stays within the store, since every propagator spares it.
theorem possibleIff ∀ (grid: Grid Tile) (known: Map Position Shape) (final: Store Position Shape)
    (position: Position) (shape: Shape)
    (run: Propagated Position Shape (Board.ofGrid grid).asConstraintProblem known final):
    Possible grid position shape ↔ shape ∈ shapesLeft final position :=
  {
    forward = (possible, supported, inPossible) =>
      let within :=
        run.keepsSpared possible (supportedSpared grid possible supported) (supportedContained grid possible supported)
      let allowed := within position shape inPossible
      match finalCell grid final position run.shrinks with
        | Inl (_, (left, found, _)) =>
          rewrite found then (rewrite Store.allowsCell final position shape, found at allowed then allowed)
        | Inr (_, absent) =>
          Void.impossible
            (Bool.falseNotTrue (rewrite Store.allowsCell final position shape, absent at allowed then allowed)),
    backward = inLeft => (shapesLeft final, leftSupported grid known final run, inLeft)
  }

--| `deduce` settles a tile exactly when one shape is left there, so exactly when that shape is
--| deduced.
theorem deducedIff ∀ (grid: Grid Tile) (known: Map Position Shape) (final: Store Position Shape)
    (position: Position) (shape: Shape)
    (run: Propagated Position Shape (Board.ofGrid grid).asConstraintProblem known final):
    known.get position = Some shape ↔ Deduced grid position shape :=
  let problem := (Board.ofGrid grid).asConstraintProblem
  let possible := (other: Shape) => possibleIff grid known final position other run
  {
    forward = settled =>
      let (_, value) := settledGet final problem.variables.toList position shape (rewrite run.settles then settled)
      match finalCell grid final position run.shrinks with
        | Inr (_, absent) => Void.impossible (Option.noneNotSome shape (rewrite absent at value then value))
        | Inl (_, (left, found, _)) =>
          let fromLeft: (if left.size == 1 then left.min else None) = Some shape := rewrite found at value then value
          match one: left.size == 1 with
            | True =>
              let least: left.min = Some shape := fromLeft
              let inLeft: shape ∈ shapesLeft final position := rewrite found then Set.containsMin left shape least
              (
                (possible shape).backward inLeft,
                other otherPossible =>
                  let otherLeft := (possible other).forward otherPossible
                  let otherIn: other ∈ left := rewrite found at otherLeft then otherLeft
                  Set.sizeOneOnlyMin left shape other (DecEq.sound one) least otherIn
              ),
    backward = (shapePossible, only) =>
      match finalCell grid final position run.shrinks with
        | Inr (_, absent) =>
          let inLeft := (possible shape).forward shapePossible
          Void.impossible (rewrite absent at inLeft then cases)
        | Inl (holds, (left, found, _)) =>
          let shapeLeft := (possible shape).forward shapePossible
          let inLeft: shape ∈ left := rewrite found at shapeLeft then shapeLeft
          let onlyLeft := (other: Shape) (otherIn: other ∈ left) =>
            only other ((possible other).backward (rewrite found then otherIn))
          let (least, isLeast) := Set.minOfContains left shape inLeft
          let sameLeast: least = shape := onlyLeft least (Set.containsMin left least isLeast)
          let sized: left.size = 1 := sizeOneOf left shape inLeft onlyLeft
          let value: final.value position = Some shape := rewrite found, sized, isLeast, sameLeast
          let member: position ∈ problem.variables.toList :=
            (Set.memToList problem.variables position).backward ((variablesIff grid position).backward holds)
          rewrite <- run.settles then settledGetOf final problem.variables.toList position shape member value
  }

theorem solvePart1Deduced ∀ (grid: Grid Tile) (known: Map Position Shape)
    (deduced: (Board.ofGrid grid).asConstraintProblem.deduce = Aoc.Common.Inference.Deduced known):
    Fail.toResult (() => solvePart1 grid) = Ok (totalPrintTime known) :=
  rewrite deduced

--| An answer from part 1 is the print time of the deduced traces: `deduce` answered, and what it
--| settled is what is deduced (`deducedIff`).
theorem part1Sound ∀ (grid: Grid Tile) (time: Nat)
    (solved: Fail.toResult (() => solvePart1 grid) = Ok time):
    Part1Answer grid time :=
  match deduced: (Board.ofGrid grid).asConstraintProblem.deduce with
    | Aoc.Common.Inference.Deduced known =>
      let same: totalPrintTime known = time :=
        Result.okInjective (Eq.trans (solvePart1Deduced grid known deduced).flipped solved)
      let (final, run) := ConstraintProblem.deducePropagated _ known deduced
      (
        known,
        position shape => deducedIff grid known final position shape run,
        rewrite <- printTimeMeans known then same
      )

--| Part 1's problem is lawful: each propagator is the `full` one of a link.
theorem problemLawful ∀ (grid: Grid Tile): (Board.ofGrid grid).asConstraintProblem.Lawful :=
  Constraint.lawfulOfProblem _ (c member =>
    let (position, neighbour, direction, _, _, _, made) := constraintOf grid c member
    rewrite made then
      Constraint.linkLawful position neighbour
        (mine theirs => mine.meets theirs direction)
        [Propagator.full]
        (make listed =>
          match listed with
            | Inl same => rewrite <- same then Propagator.fullLawful _ _ _ [Propagator.full]
            | Inr none => Void.impossible none))

--| A valid repair is a solution of part 1's problem: its shapes are on exactly the tiles that hold
--| a trace, among the shapes each starts with, and meet across every link.
theorem repairSolution ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (valid: ValidRepair grid shapes):
    (Board.ofGrid grid).asConstraintProblem.Solution shapes :=
  let problem := (Board.ofGrid grid).asConstraintProblem
  let ((covers, keeps), joined) := valid
  let supported := repairSupported grid shapes covers keeps joined
  let contained := supportedContained grid (repairPossible shapes) supported
  (
    position member =>
      let holds := (variablesIff grid position).forward member
      let (shape, found) := Map.getOfContains shapes position ((covers position).backward holds)
      let allowed := contained position shape (getRepairPossible shapes position shape found)
      (shape, found, (problem.storeAllows position shape member).forward allowed),
    position outside =>
      match found: shapes.get position with
        | Some shape =>
          Void.impossible
            (outside
              ((variablesIff grid position).backward
                ((covers position).forward (Map.containsOfGet shapes position shape found))))
        | None => byComputing,
    c member =>
      let (position, neighbour, direction, stepped, holds, holdsThere, made) := constraintOf grid c member
      let (shape, found) := Map.getOfContains shapes position ((covers position).backward holds)
      let (other, foundThere) := Map.getOfContains shapes neighbour ((covers neighbour).backward holdsThere)
      let across :=
        supportedAcross grid (repairPossible shapes) position neighbour direction supported stepped holds holdsThere
      let (met, metPossible, meets) := across.left shape (getRepairPossible shapes position shape found)
      let same: met = other :=
        Option.someInjective (Eq.trans (repairPossibleGet shapes neighbour met metPossible).flipped foundThere)
      rewrite made, found, foundThere, <- same then meets
  )

--| Part 1 answers whenever the board can be repaired at all: the repair is a solution, so `deduce`
--| finds no conflict (`ConstraintProblem.deduceConflict`).
theorem part1Answers ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (valid: ValidRepair grid shapes):
    ∃ (time: Nat) => Fail.toResult (() => solvePart1 grid) = Ok time :=
  match deduced: (Board.ofGrid grid).asConstraintProblem.deduce with
    | Aoc.Common.Inference.Deduced known => (totalPrintTime known, solvePart1Deduced grid known deduced)
    | Aoc.Common.Inference.Conflict variable constraint =>
      Void.impossible
        (ConstraintProblem.deduceConflict _ variable constraint shapes
          (problemLawful grid)
          deduced
          (repairSolution grid shapes valid))

-- Layer 3: the loop check

--| `isSingleLoop` accepts exactly the joined traces, at least one, that form one connected circuit.
theorem isSingleLoopMeans ∀ (shapes: Map Position Shape):
    isSingleLoop shapes = True
      ↔ Joined shapes
        ∧ (∃ (position: Position) => position ∈ shapes)
        ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b :=
  ?

-- Layer 4: part 2

--| An answer from part 2 is the print time of the board's only single-loop repair.
theorem part2Sound ∀ (grid: Grid Tile) (time: Nat)
    (solved: Fail.toResult (() => solvePart2 grid) = Ok time):
    Part2Answer grid time :=
  ?

--| Part 2 answers whenever the board has exactly one single-loop repair.
theorem part2Answers ∀ (grid: Grid Tile) (shapes: Map Position Shape)
    (loop: SingleLoop grid shapes)
    (only: ∀ (other: Map Position Shape) => SingleLoop grid other → other = shapes):
    Fail.toResult (() => solvePart2 grid) = Ok (printTime shapes) :=
  ?

-- From the input text

--| An answer part 1 gives for the input is the print time of the deduced traces of the board it
--| sketches.
theorem part1SoundFromInput ∀ (input: Text) (time: Nat)
    (solved: Fail.toResult (() => parseBoard input |> solvePart1) = Ok time):
    ∃ (grid: Grid Tile) => Sketches input grid ∧ Part1Answer grid time :=
  Fail.thenEqOk [t := () => parseBoard input] [k := solvePart1] solved (grid parsed answered =>
    (grid, parseSketched input grid parsed, part1Sound grid time answered))

--| Part 1 answers for any input sketching a board that can be repaired.
theorem part1AnswersFromInput ∀ (input: Text) (grid: Grid Tile) (shapes: Map Position Shape)
    (sketched: Sketches input grid)
    (valid: ValidRepair grid shapes):
    ∃ (time: Nat) => Fail.toResult (() => parseBoard input |> solvePart1) = Ok time :=
  rewrite Fail.toResultThen (() => parseBoard input) solvePart1, parseComplete input grid sketched then
    part1Answers grid shapes valid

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
