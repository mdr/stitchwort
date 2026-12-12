--| Plain walks never come back to a tile they left: what a walk from the start has visited is
--| closed off behind it, so the tile ahead, when it links back, is still unvisited. With that, a
--| walk that jumps along chains of settled tiles is a plain walk over the settled tiles and the
--| completion together, and a walk to a gap can be walked back the other way.

namespace Aoc.Year2026.Day09.Proofs.Fresh
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (Connects, Linked)
import Aoc.Year2026.Day09.Proofs.Loop (..)
import Aoc.Year2026.Day09.Proofs.Chains (..)
import Aoc.Common (Direction, Position)
import Aoc.Common.Proofs (directionOfStep, oppositeOpposite, stepOpposite)
import Std (Bool, DecEq, Eq, Map, Nat, Option, Set, Void)

--| A plain walk from `start`, now at `at` and leaving towards `leaving` with `unvisited` left:
--| the tiles it has taken out of `unvisited` have every linked tile taken out too, or are linked
--| to the start, except at `at`, whose way on leads to an unvisited tile or the start.
type Fresh (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (unvisited: Set Position): Prop = {
  shaped: ∃ (shape: Shape) => shapes.get at = Some shape ∧ Connects shape leaving,
  placed: at = start ∨ at ∉ unvisited,
  ahead: ∀ (next: Position) (shape: Shape) => at.step leaving = Some next
    → shapes.get next = Some shape
    → Connects shape leaving.opposite
    → next ≠ start
    → next ∈ unvisited,
  --| The way `at` was entered by.
  back: at ≠ start
    → ∀ (other: Position) => Linked shapes at other → at.step leaving ≠ Some other → other ∉ unvisited ∨ other = start,
  behind: ∀ (position other: Position) => position ∉ unvisited
    → position ≠ at
    → position ≠ start
    → Linked shapes position other
    → other ∉ unvisited ∨ other = start
}

theorem inRemoved ∀ (set: Set Position) (key position: Position) (held: position ∈ set.remove key): position ∈ set :=
  match DecEq.split position key with
    | Inl same => Void.impossible (notInRemove set key (rewrite same at held then held))
    | Inr other => rewrite Set.containsRemoveOther set key position other at held then held

theorem inRemove ∀ (set: Set Position) (key position: Position)
    (held: position ∈ set)
    (other: position ≠ key):
    position ∈ set.remove key :=
  rewrite Set.containsRemoveOther set key position other then held

theorem outRemove ∀ (set: Set Position) (key position: Position) (out: position ∉ set): position ∉ set.remove key :=
  held => out (inRemoved set key position held)

theorem linkedOfStep ∀ (shapes: Map Position Shape) (position next: Position)
    (direction: Direction) (shape other: Shape)
    (stepped: position.step direction = Some next)
    (got: shapes.get position = Some shape)
    (connects: Connects shape direction)
    (found: shapes.get next = Some other)
    (back: Connects other direction.opposite):
    Linked shapes position next :=
  (direction, shape, stepped, got, connects, (next, other, stepped, found, back))

--| Two steps from one tile to the same tile go the same way.
theorem stepSame ∀ (position next: Position) (one other: Direction)
    (first: position.step one = Some next)
    (second: position.step other = Some next):
    one = other :=
  Eq.trans (directionOfStep position one next first).flipped (directionOfStep position other next second)

--| A walk starts fresh when every trace is still unvisited.
theorem freshStart ∀ (shapes: Map Position Shape) (start: Position) (leaving: Direction)
    (unvisited: Set Position) (shape: Shape)
    (inside: ∀ (position: Position) (other: Shape) => shapes.get position = Some other → position ∈ unvisited)
    (found: shapes.get start = Some shape)
    (connects: Connects shape leaving):
    Fresh shapes start start leaving unvisited :=
  {
    shaped = (shape, found, connects),
    placed = Inl byComputing,
    ahead = (next other _ got _ _ => inside next other got),
    back = (notStart => (notStart byComputing).impossible),
    behind = (position _ out _ _ link =>
      let (_, own, _, got, _, _) := link
      (out (inside position own got)).impossible)
  }

--| A step onto a tile that links back stays fresh, the tile having been unvisited.
theorem freshStep ∀ (shapes: Map Position Shape) (start at next: Position) (leaving onward: Direction)
    (unvisited: Set Position) (shape: Shape)
    (fresh: Fresh shapes start at leaving unvisited)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (found: shapes.get next = Some shape)
    (ends: shape.otherEnd leaving.opposite = Some onward):
    next ∈ unvisited ∧ Fresh shapes start next onward (unvisited.remove next) :=
  let (arrives, leaves, turns) := (otherEndSome shape leaving.opposite onward).forward ends
  let present := fresh.ahead next shape stepped found arrives notStart
  let backStep: next.step leaving.opposite = Some at := stepOpposite at leaving next stepped
  (
    present,
    {
      shaped = (shape, found, leaves),
      placed = Inr (notInRemove unvisited next),
      ahead = (other otherShape onwardStep otherFound otherBack otherNotStart =>
        let notNext: other ≠ next := same => stepNotSelf next onward (rewrite same at onwardStep then onwardStep)
        match DecEq.split other at with
          | Inl same =>
            Void.impossible
              (turns (stepSame next at leaving.opposite onward backStep (rewrite same at onwardStep then onwardStep)))
          | Inr notAt =>
            match c: unvisited.contains other with
              | True => inRemove unvisited next other c notNext
              | False =>
                let link :=
                  linkedOfStep shapes other next onward.opposite otherShape shape
                    (stepOpposite next onward other onwardStep)
                    otherFound
                    otherBack
                    found
                    (rewrite oppositeOpposite onward then leaves)
                match fresh.behind other next (missingOf unvisited other c) notAt otherNotStart link with
                  | Inl out => (out present).impossible
                  | Inr isStart => (notStart isStart).impossible),
      back = (_ other link notOnward =>
        let (direction, own, linkStep, got, connects, _) := link
        let same: own = shape := Option.someInjective (Eq.trans got.flipped found)
        match twoEnds shape leaving.opposite onward direction arrives leaves turns
          (rewrite same at connects then connects) with
          | Inl backward =>
            let isAt: other = at :=
              Option.someInjective (Eq.trans (rewrite backward at linkStep then linkStep).flipped backStep)
            rewrite isAt then
              match fresh.placed with
                | Inl atStart => Inr atStart
                | Inr out => Inl (outRemove unvisited next at out)
          | Inr forward => (notOnward (rewrite forward at linkStep then linkStep)).impossible),
      behind = (position other out notNext notStart' link =>
        let wasOut: position ∉ unvisited := held => out (inRemove unvisited next position held notNext)
        let lift := (result: other ∉ unvisited ∨ other = start) =>
          match result with
            | Inl gone => Inl (outRemove unvisited next other gone)
            | Inr isStart => Inr isStart
        match DecEq.split position at with
          | Inl same =>
            match DecEq.split other next with
              | Inl isNext => Inl (rewrite isNext then notInRemove unvisited next)
              | Inr notNextOther =>
                let atLink: Linked shapes at other := rewrite same at link then link
                let notAhead: at.step leaving ≠ Some other := ahead =>
                  notNextOther (Option.someInjective (Eq.trans ahead.flipped stepped))
                lift (fresh.back (rewrite <- same then notStart') other atLink notAhead)
          | Inr notAt => lift (fresh.behind position other wasOut notAt notStart' link))
    }
  )

-- Steps of a walk, whatever it ends in

theorem longerZero ∀ (trail: Trail): trail.longer 0 = trail := match trail with
  | Loop _ => byComputing
  | OpenAt _ _ _ => byComputing

theorem longerTwice ∀ (trail: Trail) (first second: Nat):
    (trail.longer first).longer second = trail.longer (first + second) :=
  match trail with
    | Loop length =>
      let sum: length + first + second = length + (first + second) := arithmetic
      rewrite sum
    | OpenAt _ _ length =>
      let sum: length + first + second = length + (first + second) := arithmetic
      rewrite sum

theorem otherEndFlip ∀ (shape: Shape) (one other: Direction)
    (ends: shape.otherEnd one = Some other):
    shape.otherEnd other = Some one :=
  let (connectsOne, connectsOther, different) := (otherEndSome shape one other).forward ends
  (otherEndSome shape other one).backward (connectsOther, connectsOne, same => different same.flipped)

theorem followStep ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving onward: Direction) (unvisited: Set Position) (shape: Shape) (trail: Trail)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (found: shapeAt next = Some shape)
    (present: next ∈ unvisited)
    (ends: shape.otherEnd leaving.opposite = Some onward)
    (rest: follow shapeAt chains start next onward (unvisited.remove next) = Some trail):
    follow shapeAt chains start at leaving unvisited = Some (trail.longer 1) :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, found, present, ends, rest

theorem followStepOf ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (shape: Shape) (trail: Trail)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (found: shapeAt next = Some shape)
    (walked: follow shapeAt chains start at leaving unvisited = Some trail):
    next ∈ unvisited
      ∧ ∃ (onward: Direction) (inner: Trail) => shape.otherEnd leaving.opposite = Some onward
        ∧ follow shapeAt chains start next onward (unvisited.remove next) = Some inner
        ∧ trail = inner.longer 1 :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, found at walked then
    match present: unvisited.contains next with
      | True =>
        match ends: shape.otherEnd leaving.opposite with
          | Some onward =>
            match rest: follow shapeAt chains start next onward (unvisited.remove next) with
              | Some inner => (present, onward, inner, ends, byComputing, (Option.someInjective walked).flipped)

theorem followJumpOf ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position) (far: ChainEnd) (trail: Trail)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (jump: chains.get { tile = next, towards = leaving.opposite } = Some far)
    (walked: follow shapeAt chains start at leaving unvisited = Some trail):
    next ∈ unvisited
      ∧ ∃ (inner: Trail) => follow shapeAt chains start far.tile far.towards (unvisited.remove next) = Some inner
        ∧ trail = inner.longer far.length :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, jump at walked then
    match present: unvisited.contains next with
      | True =>
        match rest: follow shapeAt chains start far.tile far.towards (unvisited.remove next) with
          | Some inner => (present, inner, byComputing, (Option.someInjective walked).flipped)

theorem followGapOf ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at next: Position)
    (leaving: Direction) (unvisited: Set Position)
    (stepped: at.step leaving = Some next)
    (notStart: next ≠ start)
    (noJump: chains.get { tile = next, towards = leaving.opposite } = None)
    (missing: shapeAt next = None):
    follow shapeAt chains start at leaving unvisited = Some (OpenAt next leaving.opposite 0) :=
  rewrite follow.unfold, stepped, DecEq.falseOfNe notStart, noJump, missing

theorem followCloseOpen ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at gap: Position)
    (leaving side: Direction) (unvisited: Set Position) (length: Nat)
    (stepped: at.step leaving = Some start)
    (walked: follow shapeAt chains start at leaving unvisited = Some (OpenAt gap side length)):
    Void :=
  rewrite follow.unfold, stepped, DecEq.refl start at walked then
    match startShape: shapeAt start with
      | Some startsAs =>
        match backs: startsAs.connects leaving.opposite with
          | False => cases

theorem knownNotStart ∀ (known: Map Position Shape) (start position: Position) (shape: Shape)
    (startOut: known.get start = None)
    (got: known.get position = Some shape):
    position ≠ start :=
  same => Option.noneNotSome shape (Eq.trans startOut.flipped (rewrite <- same then got))

-- Chains walked tile by tile

--| A fresh plain walk entering a chain of settled tiles walks it to its far end, still fresh.
theorem plainChain ∀ (shapes known: Map Position Shape) (start at: Position) (leaving: Direction)
    (visit unvisited: Set Position) (far: ChainEnd)
    (knownIn: Within known shapes)
    (startOut: known.get start = None)
    (fresh: Fresh shapes start at leaving unvisited)
    (chain: farEnd known at leaving visit = Some far):
    ∃ (later: Set Position) (steps: Nat) => far.length = steps + 1
      ∧ Fresh shapes start far.tile far.towards later
      ∧ (∀ (trail: Trail) => follow shapes.get Map.empty start far.tile far.towards later = Some trail
        → follow shapes.get Map.empty start at leaving unvisited = Some (trail.longer steps))
      ∧ later ⊆ unvisited
      ∧ (far.tile = at ∨ far.tile ∈ unvisited)
    decreasing visit.size
:=
  rewrite farEnd.unfold at chain then
    match connected: connectedNext known at leaving with
      | None =>
        rewrite <- Option.someInjective chain then
          (
            unvisited,
            0,
            byComputing,
            fresh,
            trail walked => rewrite longerZero trail then walked,
            Set.subsetRefl unvisited,
            Inl byComputing
          )
      | Some (next, shape) =>
        match present: visit.contains next with
          | True =>
            match ends: shape.otherEnd leaving.opposite with
              | Some onward =>
                match rest: farEnd known next onward (visit.remove next) with
                  | Some inner =>
                    rewrite <- Option.someInjective chain then
                      let (stepped, got, _) := connectedNextSome known at next leaving shape connected
                      let notStart := knownNotStart known start next shape startOut got
                      let found := knownIn next shape got
                      let (inUnvisited, freshNext) :=
                        freshStep shapes start at next leaving onward unvisited shape fresh stepped notStart found ends
                      let (later, steps, counted, freshFar, onwards, shrinks, farIn) :=
                        plainChain shapes known start next onward
                          (visit.remove next)
                          (unvisited.remove next)
                          inner
                          knownIn
                          startOut
                          freshNext
                          rest
                          [decreasing := Set.removeSmaller visit next present]
                      (
                        later,
                        steps + 1,
                        rewrite counted then byComputing,
                        freshFar,
                        trail walked =>
                          rewrite <- longerTwice trail steps 1 then
                            followStep shapes.get Map.empty start at next leaving onward unvisited shape
                              (trail.longer steps)
                              stepped
                              notStart
                              byComputing
                              found
                              inUnvisited
                              ends
                              (onwards trail walked),
                        Set.subsetTrans later (unvisited.remove next) unvisited shrinks (inRemoved unvisited next),
                        Inr
                          (match farIn with
                            | Inl isNext => rewrite isNext then inUnvisited
                            | Inr inRest => inRemoved unvisited next inner.tile inRest)
                      )

-- Chained walks as plain walks

--| A walk with chains that closes into a loop, over shapes the plain map extends, closes the same
--| loop as a fresh plain walk.
theorem chainedLoopPlain ∀ (shapes known: Map Position Shape) (shapeAt: Position → Option Shape) (start at: Position)
    (leaving: Direction) (unvisited visit: Set Position) (length: Nat)
    (knownIn: Within known shapes)
    (shapeIn: ∀ (position: Position) (shape: Shape) => shapeAt position = Some shape → shapes.get position = Some shape)
    (startOut: known.get start = None)
    (fresh: Fresh shapes start at leaving visit)
    (chained: follow shapeAt (chainEnds known) start at leaving unvisited = Some (Loop length)):
    follow shapes.get Map.empty start at leaving visit = Some (Loop length)
    decreasing unvisited.size
:=
  match stepped: at.step leaving with
    | None => (followNoStep shapeAt (chainEnds known) start at leaving unvisited length stepped chained).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          let toStart: at.step leaving = Some start := rewrite <- same then stepped
          let (startsAs, startShape, backs) :=
            followCloseShape shapeAt (chainEnds known) start at leaving unvisited length toStart chained
          let one := followClose shapeAt (chainEnds known) start at leaving unvisited length toStart chained
          rewrite one then
            followCloseBack shapes.get Map.empty start at leaving visit startsAs toStart
              (shapeIn start startsAs startShape)
              backs
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, counted) :=
                followJump shapeAt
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
              let found := knownIn next shape got
              let (inVisit, freshNext) :=
                freshStep shapes start at next leaving other visit shape fresh stepped notStart found ends
              let (later, steps, lengthIs, freshFar, onwards, _, _) :=
                plainChain shapes known start next other
                  (known.keySet.remove next)
                  (visit.remove next)
                  far
                  knownIn
                  startOut
                  freshNext
                  chain
              let restPlain :=
                chainedLoopPlain shapes known shapeAt start far.tile far.towards
                  (unvisited.remove next)
                  later
                  inner
                  knownIn
                  shapeIn
                  startOut
                  freshFar
                  rest
                  [decreasing := Set.removeSmaller unvisited next present]
              rewrite counted, lengthIs then
                followStep shapes.get Map.empty start at next leaving other visit shape
                  (Loop (inner + steps))
                  stepped
                  notStart
                  byComputing
                  found
                  inVisit
                  ends
                  (onwards (Loop inner) restPlain)
            | None =>
              match found: shapeAt next with
                | None =>
                  (followGap shapeAt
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
                    chained).impossible
                | Some shape =>
                  let (present, onward, inner, ends, rest, counted) :=
                    followTile shapeAt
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
                  let plainFound := shapeIn next shape found
                  let (inVisit, freshNext) :=
                    freshStep shapes start at next leaving onward visit shape fresh stepped notStart plainFound ends
                  rewrite counted then
                    followTileBack shapes.get Map.empty start at next leaving onward visit shape inner stepped notStart
                        byComputing plainFound inVisit ends
                        (chainedLoopPlain shapes known shapeAt start next onward
                          (unvisited.remove next)
                          (visit.remove next)
                          inner
                          knownIn
                          shapeIn
                          startOut
                          freshNext
                          rest
                          [decreasing := Set.removeSmaller unvisited next present])

theorem openLongerBy ∀ (trail: Trail) (by: Nat) (gap: Position) (side: Direction) (length: Nat)
    (longer: Some (trail.longer by) = Some (OpenAt gap side length)):
    ∃ (inner: Nat) => trail = OpenAt gap side inner ∧ length = inner + by :=
  match trail with | OpenAt _ _ inner => (inner, cases, cases)

theorem openSame ∀ (gap other: Position) (side otherSide: Direction) (length otherLength: Nat)
    (same: Some (OpenAt gap side length) = Some (OpenAt other otherSide otherLength)):
    gap = other ∧ side = otherSide ∧ length = otherLength :=
  cases

theorem followNoStepAny ∀ (shapeAt: Position → Option Shape) (chains: Map LooseEnd ChainEnd) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (trail: Trail)
    (stepped: at.step leaving = None)
    (walked: follow shapeAt chains start at leaving unvisited = Some trail):
    Void :=
  rewrite follow.unfold, stepped at walked then cases

--| A chain is at least its first tile long.
theorem farEndLength ∀ (known: Map Position Shape) (at: Position) (leaving: Direction)
    (visit: Set Position) (far: ChainEnd)
    (chain: farEnd known at leaving visit = Some far):
    1 ≤ far.length
    decreasing visit.size
:=
  rewrite farEnd.unfold at chain then
    match connected: connectedNext known at leaving with
      | None => rewrite <- Option.someInjective chain
      | Some (next, shape) =>
        match present: visit.contains next with
          | True =>
            match ends: shape.otherEnd leaving.opposite with
              | Some onward =>
                match rest: farEnd known next onward (visit.remove next) with
                  | Some inner =>
                    rewrite <- Option.someInjective chain then
                      let _ :=
                        farEndLength known next onward
                          (visit.remove next)
                          inner
                          rest
                          [decreasing := Set.removeSmaller visit next present]
                      arithmetic

--| A walk that stops open without a step stopped at the tile it steps to, facing back.
theorem openZero ∀ (shapeAt: Position → Option Shape) (known: Map Position Shape) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (gap: Position) (side: Direction)
    (walked: follow shapeAt (chainEnds known) start at leaving unvisited = Some (OpenAt gap side 0)):
    at.step leaving = Some gap ∧ side = leaving.opposite :=
  match stepped: at.step leaving with
    | None => (followNoStepAny shapeAt (chainEnds known) start at leaving unvisited _ stepped walked).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          (followCloseOpen shapeAt
            (chainEnds known)
            start
            at
            gap
            leaving
            side
            unvisited
            0
            (rewrite <- same then stepped)
            walked).impossible
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (_, inner, _, isLonger) :=
                followJumpOf shapeAt
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far _
                  stepped
                  notStart
                  jump
                  walked
              let (_, _, counted) := openLongerBy inner far.length gap side 0 (rewrite <- isLonger)
              let (_, _, _, _, chain) := chainLookup known next leaving.opposite far jump
              let _ := farEndLength known next _ _ far chain
              (arithmetic: Void).impossible
            | None =>
              match found: shapeAt next with
                | None =>
                  let (isGap, isSide, _) :=
                    openSame next gap leaving.opposite side 0 0
                      (Eq.trans
                        (followGapOf shapeAt
                          (chainEnds known)
                          start
                          at
                          next
                          leaving
                          unvisited
                          stepped
                          notStart
                          jump
                          found).flipped
                        walked)
                  (rewrite <- isGap then byComputing, isSide.flipped)
                | Some shape =>
                  let (_, _, inner, _, _, isLonger) :=
                    followStepOf shapeAt
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape _
                      stepped
                      notStart
                      jump
                      found
                      walked
                  let (_, _, counted) := openLongerBy inner 1 gap side 0 (rewrite <- isLonger)
                  (arithmetic: Void).impossible

--| A walk with chains stops open only at a tile with no shape.
theorem openGapMissing ∀ (shapeAt: Position → Option Shape) (known: Map Position Shape) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (gap: Position) (side: Direction) (length: Nat)
    (walked: follow shapeAt (chainEnds known) start at leaving unvisited = Some (OpenAt gap side length)):
    shapeAt gap = None
    decreasing unvisited.size
:=
  match stepped: at.step leaving with
    | None => (followNoStepAny shapeAt (chainEnds known) start at leaving unvisited _ stepped walked).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          (followCloseOpen shapeAt
            (chainEnds known)
            start
            at
            gap
            leaving
            side
            unvisited
            length
            (rewrite <- same then stepped)
            walked).impossible
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, isLonger) :=
                followJumpOf shapeAt
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far _
                  stepped
                  notStart
                  jump
                  walked
              let (innerLength, isOpen, _) := openLongerBy inner far.length gap side length (rewrite <- isLonger)
              openGapMissing shapeAt known start far.tile far.towards
                (unvisited.remove next)
                gap
                side
                innerLength
                (rewrite <- isOpen then rest)
                [decreasing := Set.removeSmaller unvisited next present]
            | None =>
              match found: shapeAt next with
                | None =>
                  let (isGap, _, _) :=
                    openSame next gap leaving.opposite side 0 length
                      (Eq.trans
                        (followGapOf shapeAt
                          (chainEnds known)
                          start
                          at
                          next
                          leaving
                          unvisited
                          stepped
                          notStart
                          jump
                          found).flipped
                        walked)
                  rewrite <- isGap then found
                | Some shape =>
                  let (present, onward, inner, _, rest, isLonger) :=
                    followStepOf shapeAt
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape _
                      stepped
                      notStart
                      jump
                      found
                      walked
                  let (innerLength, isOpen, _) := openLongerBy inner 1 gap side length (rewrite <- isLonger)
                  openGapMissing shapeAt known start next onward
                    (unvisited.remove next)
                    gap
                    side
                    innerLength
                    (rewrite <- isOpen then rest)
                    [decreasing := Set.removeSmaller unvisited next present]

--| A walk with chains that stops open at the plain walk's origin, over shapes the plain map
--| extends, is a fresh plain walk that closes there; the tile it last steps through, if any, was
--| still unvisited.
theorem chainedOpenClose ∀ (shapes known: Map Position Shape) (shapeAt: Position → Option Shape)
    (start origin at: Position) (leaving: Direction) (unvisited visit: Set Position) (side: Direction)
    (length: Nat) (originShape: Shape)
    (knownIn: Within known shapes)
    (shapeIn: ∀ (position: Position) (shape: Shape) => shapeAt position = Some shape → shapes.get position = Some shape)
    (originOut: known.get origin = None)
    (originFound: shapes.get origin = Some originShape)
    (originConnects: Connects originShape side)
    (fresh: Fresh shapes origin at leaving visit)
    (chained: follow shapeAt (chainEnds known) start at leaving unvisited = Some (OpenAt origin side length)):
    follow shapes.get Map.empty origin at leaving visit = Some (Loop (length + 1))
      ∧ (length = 0 ∨ ∀ (last: Position) => origin.step side = Some last → last ∈ visit)
    decreasing unvisited.size
:=
  let originBare := openGapMissing shapeAt known start at leaving unvisited origin side length chained
  match stepped: at.step leaving with
    | None => (followNoStepAny shapeAt (chainEnds known) start at leaving unvisited _ stepped chained).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          (followCloseOpen shapeAt
            (chainEnds known)
            start
            at
            origin
            leaving
            side
            unvisited
            length
            (rewrite <- same then stepped)
            chained).impossible
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, isLonger) :=
                followJumpOf shapeAt
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far _
                  stepped
                  notStart
                  jump
                  chained
              let (innerLength, isOpen, counted) :=
                openLongerBy inner far.length origin side length (rewrite <- isLonger)
              let (shape, other, got, ends, chain) := chainLookup known next leaving.opposite far jump
              let notOrigin := knownNotStart known origin next shape originOut got
              let found := knownIn next shape got
              let (inVisit, freshNext) :=
                freshStep shapes origin at next leaving other visit shape fresh stepped notOrigin found ends
              let (later, steps, lengthIs, freshFar, onwards, shrinks, farIn) :=
                plainChain shapes known origin next other
                  (known.keySet.remove next)
                  (visit.remove next)
                  far
                  knownIn
                  originOut
                  freshNext
                  chain
              let restOpen: follow shapeAt (chainEnds known) start far.tile far.towards (unvisited.remove next)
                = Some (OpenAt origin side innerLength) :=
                rewrite <- isOpen then rest
              let (closes, lastIn) :=
                chainedOpenClose shapes known shapeAt start origin far.tile far.towards
                  (unvisited.remove next)
                  later
                  side
                  innerLength
                  originShape
                  knownIn
                  shapeIn
                  originOut
                  originFound
                  originConnects
                  freshFar
                  restOpen
                  [decreasing := Set.removeSmaller unvisited next present]
              let whole :=
                followStep shapes.get Map.empty origin at next leaving other visit shape
                  ((Loop (innerLength + 1)).longer steps)
                  stepped
                  notOrigin
                  byComputing
                  found
                  inVisit
                  ends
                  (onwards (Loop (innerLength + 1)) closes)
              let sum: innerLength + 1 + steps + 1 = length + 1 := arithmetic
              (
                rewrite sum at whole then whole,
                Inr (last lastStep =>
                  match lastIn with
                    | Inl zero =>
                      let (farStep, isSide) :=
                        openZero shapeAt known start far.tile far.towards
                          (unvisited.remove next)
                          origin
                          side
                          (rewrite <- zero then restOpen)
                      let isFar: last = far.tile :=
                        Option.someInjective
                          (Eq.trans lastStep.flipped
                            (rewrite isSide then stepOpposite far.tile far.towards origin farStep))
                      rewrite isFar then
                        match farIn with
                          | Inl isNext => rewrite isNext then inVisit
                          | Inr inRest => inRemoved visit next far.tile inRest
                    | Inr beyond => inRemoved visit next last (shrinks last (beyond last lastStep)))
              )
            | None =>
              match found: shapeAt next with
                | None =>
                  let (isOrigin, isSide, isZero) :=
                    openSame next origin leaving.opposite side 0 length
                      (Eq.trans
                        (followGapOf shapeAt
                          (chainEnds known)
                          start
                          at
                          next
                          leaving
                          unvisited
                          stepped
                          notStart
                          jump
                          found).flipped
                        chained)
                  let toOrigin: at.step leaving = Some origin := rewrite <- isOrigin then stepped
                  let backs: originShape.connects leaving.opposite = True :=
                    (connectsMeans originShape leaving.opposite).backward (rewrite isSide then originConnects)
                  rewrite <- isZero then
                    (
                      followCloseBack shapes.get Map.empty origin at leaving visit originShape toOrigin originFound
                          backs,
                      Inl byComputing
                    )
                | Some shape =>
                  let notOrigin: next ≠ origin := same =>
                    Option.noneNotSome shape (Eq.trans originBare.flipped (rewrite <- same then found))
                  let (present, onward, inner, ends, rest, isLonger) :=
                    followStepOf shapeAt
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape _
                      stepped
                      notStart
                      jump
                      found
                      chained
                  let (innerLength, isOpen, counted) := openLongerBy inner 1 origin side length (rewrite <- isLonger)
                  let plainFound := shapeIn next shape found
                  let (inVisit, freshNext) :=
                    freshStep shapes origin at next leaving onward visit shape fresh stepped notOrigin plainFound ends
                  let restOpen: follow shapeAt (chainEnds known) start next onward (unvisited.remove next)
                    = Some (OpenAt origin side innerLength) :=
                    rewrite <- isOpen then rest
                  let (closes, lastIn) :=
                    chainedOpenClose shapes known shapeAt start origin next onward
                      (unvisited.remove next)
                      (visit.remove next)
                      side
                      innerLength
                      originShape
                      knownIn
                      shapeIn
                      originOut
                      originFound
                      originConnects
                      freshNext
                      restOpen
                      [decreasing := Set.removeSmaller unvisited next present]
                  let whole :=
                    followStep shapes.get Map.empty origin at next leaving onward visit shape
                      (Loop (innerLength + 1))
                      stepped
                      notOrigin
                      byComputing
                      plainFound
                      inVisit
                      ends
                      closes
                  let sum: innerLength + 1 + 1 = length + 1 := arithmetic
                  (
                    rewrite sum at whole then whole,
                    Inr (last lastStep =>
                      match lastIn with
                        | Inl zero =>
                          let (nextStep, isSide) :=
                            openZero shapeAt known start next onward
                              (unvisited.remove next)
                              origin
                              side
                              (rewrite <- zero then restOpen)
                          let isNext: last = next :=
                            Option.someInjective
                              (Eq.trans lastStep.flipped (rewrite isSide then stepOpposite next onward origin nextStep))
                          rewrite isNext then inVisit
                        | Inr beyond => inRemoved visit next last (beyond last lastStep))
                  )

--| A fresh plain walk stepping onto a chain's far end walks the chain back to its first tile,
--| taking the far end out of what is unvisited.
theorem revChain ∀ (shapes known: Map Position Shape) (start tile: Position) (arrived leaving: Direction)
    (visit: Set Position) (far: ChainEnd) (own: Shape) (beyond: Position) (unvisited: Set Position)
    (knownIn: Within known shapes)
    (startOut: known.get start = None)
    (got: known.get tile = Some own)
    (ends: own.otherEnd arrived = Some leaving)
    (chain: farEnd known tile leaving visit = Some far)
    (stepped: far.tile.step far.towards = Some beyond)
    (fresh: Fresh shapes start beyond far.towards.opposite unvisited):
    ∃ (later: Set Position) => Fresh shapes start tile arrived later
      ∧ (∀ (trail: Trail) => follow shapes.get Map.empty start tile arrived later = Some trail
        → follow shapes.get Map.empty start beyond far.towards.opposite unvisited = Some (trail.longer far.length))
      ∧ later ⊆ unvisited
      ∧ far.tile ∉ later
    decreasing visit.size
:=
  let notStart := knownNotStart known start tile own startOut got
  let found := knownIn tile own got
  let back: own.otherEnd leaving.opposite.opposite = Some arrived :=
    rewrite oppositeOpposite leaving then otherEndFlip own arrived leaving ends
  rewrite farEnd.unfold at chain then
    match connected: connectedNext known tile leaving with
      | None =>
        let farIs := Option.someInjective chain
        let steppedHere: tile.step leaving = Some beyond := rewrite <- farIs at stepped then stepped
        let freshHere: Fresh shapes start beyond leaving.opposite unvisited := rewrite <- farIs at fresh then fresh
        let backStep := stepOpposite tile leaving beyond steppedHere
        let (present, freshTile) :=
          freshStep shapes start beyond tile leaving.opposite arrived unvisited own freshHere backStep notStart found
              back
        rewrite <- farIs then
          (
            unvisited.remove tile,
            freshTile,
            trail walked =>
              followStep shapes.get Map.empty start beyond tile leaving.opposite arrived unvisited own trail backStep
                  notStart byComputing found present back walked,
            inRemoved unvisited tile,
            notInRemove unvisited tile
          )
      | Some (next, shape) =>
        match present: visit.contains next with
          | True =>
            match nextEnds: shape.otherEnd leaving.opposite with
              | Some onward =>
                match rest: farEnd known next onward (visit.remove next) with
                  | Some inner =>
                    let farIs := Option.someInjective chain
                    let steppedInner: inner.tile.step inner.towards = Some beyond :=
                      rewrite <- farIs at stepped then stepped
                    let freshInner: Fresh shapes start beyond inner.towards.opposite unvisited :=
                      rewrite <- farIs at fresh then fresh
                    let (stepNext, gotNext, _) := connectedNextSome known tile next leaving shape connected
                    let (later, freshNext, onwards, shrinks, farOut) :=
                      revChain shapes known start next leaving.opposite onward
                        (visit.remove next)
                        inner
                        shape
                        beyond
                        unvisited
                        knownIn
                        startOut
                        gotNext
                        nextEnds
                        rest
                        steppedInner
                        freshInner
                        [decreasing := Set.removeSmaller visit next present]
                    let backStep := stepOpposite tile leaving next stepNext
                    let (inLater, freshTile) :=
                      freshStep shapes start next tile leaving.opposite arrived later own freshNext backStep notStart
                          found back
                    rewrite <- farIs then
                      (
                        later.remove tile,
                        freshTile,
                        trail walked =>
                          let whole :=
                            onwards
                              (trail.longer 1)
                              (followStep shapes.get Map.empty start next tile leaving.opposite arrived later own trail
                                  backStep notStart byComputing found inLater back walked)
                          let sum: 1 + inner.length = inner.length + 1 := arithmetic
                          rewrite longerTwice, sum at whole then whole,
                        Set.subsetTrans (later.remove tile) later unvisited (inRemoved later tile) shrinks,
                        outRemove later tile inner.tile farOut
                      )

--| A walk with chains that stops open at a gap the plain walk starts from, walked back from the
--| gap by a fresh plain walk, comes back to the tile after where it began, facing it; and the
--| plain walk has taken the walk's last tile out of what is unvisited.
theorem plainBack ∀ (shapes known: Map Position Shape) (shapeAt: Position → Option Shape) (start origin at: Position)
    (leaving: Direction) (unvisited: Set Position) (side: Direction) (length: Nat) (later: Set Position)
    (knownIn: Within known shapes)
    (shapeIn: ∀ (position: Position) (shape: Shape) => shapeAt position = Some shape → shapes.get position = Some shape)
    (originOut: known.get origin = None)
    (chained: follow shapeAt (chainEnds known) start at leaving unvisited = Some (OpenAt origin side length))
    (fresh: Fresh shapes origin origin side later):
    ∃ (next: Position) (back: Set Position) => at.step leaving = Some next
      ∧ Fresh shapes origin next leaving.opposite back
      ∧ (∀ (trail: Trail) => follow shapes.get Map.empty origin next leaving.opposite back = Some trail
        → follow shapes.get Map.empty origin origin side later = Some (trail.longer length))
      ∧ back ⊆ later
      ∧ (length = 0 ∨ ∀ (last: Position) => origin.step side = Some last → last ∉ back)
    decreasing unvisited.size
:=
  let originBare := openGapMissing shapeAt known start at leaving unvisited origin side length chained
  match stepped: at.step leaving with
    | None => (followNoStepAny shapeAt (chainEnds known) start at leaving unvisited _ stepped chained).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          (followCloseOpen shapeAt
            (chainEnds known)
            start
            at
            origin
            leaving
            side
            unvisited
            length
            (rewrite <- same then stepped)
            chained).impossible
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, isLonger) :=
                followJumpOf shapeAt
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far _
                  stepped
                  notStart
                  jump
                  chained
              let (innerLength, isOpen, counted) :=
                openLongerBy inner far.length origin side length (rewrite <- isLonger)
              let restOpen: follow shapeAt (chainEnds known) start far.tile far.towards (unvisited.remove next)
                = Some (OpenAt origin side innerLength) :=
                rewrite <- isOpen then rest
              let (beyond, backFar, stepFar, freshFar, fromOrigin, shrinksFar, lastFar) :=
                plainBack shapes known shapeAt start origin far.tile far.towards
                  (unvisited.remove next)
                  side
                  innerLength
                  later
                  knownIn
                  shapeIn
                  originOut
                  restOpen
                  fresh
                  [decreasing := Set.removeSmaller unvisited next present]
              let (own, other, got, ends, chain) := chainLookup known next leaving.opposite far jump
              let (back, freshNext, alongChain, shrinks, farOut) :=
                revChain shapes known origin next leaving.opposite other
                  (known.keySet.remove next)
                  far
                  own
                  beyond
                  backFar
                  knownIn
                  originOut
                  got
                  ends
                  chain
                  stepFar
                  freshFar
              (
                next,
                back,
                stepped,
                freshNext,
                trail walked =>
                  let whole := fromOrigin (trail.longer far.length) (alongChain trail walked)
                  let sum: far.length + innerLength = length := arithmetic
                  rewrite longerTwice, sum at whole then whole,
                Set.subsetTrans back backFar later shrinks shrinksFar,
                Inr (last lastStep =>
                  match lastFar with
                    | Inl zero =>
                      let (farStep, isSide) :=
                        openZero shapeAt known start far.tile far.towards
                          (unvisited.remove next)
                          origin
                          side
                          (rewrite <- zero then restOpen)
                      let isFar: last = far.tile :=
                        Option.someInjective
                          (Eq.trans lastStep.flipped
                            (rewrite isSide then stepOpposite far.tile far.towards origin farStep))
                      rewrite isFar then farOut
                    | Inr gone => held => gone last lastStep (shrinks last held))
              )
            | None =>
              match found: shapeAt next with
                | None =>
                  let (isOrigin, isSide, isZero) :=
                    openSame next origin leaving.opposite side 0 length
                      (Eq.trans
                        (followGapOf shapeAt
                          (chainEnds known)
                          start
                          at
                          next
                          leaving
                          unvisited
                          stepped
                          notStart
                          jump
                          found).flipped
                        chained)
                  let freshHere: Fresh shapes origin origin leaving.opposite later := rewrite isSide then fresh
                  rewrite <- isSide, <- isZero then
                    (
                      origin,
                      later,
                      rewrite <- isOrigin then stepped,
                      freshHere,
                      trail walked => rewrite longerZero trail then walked,
                      Set.subsetRefl later,
                      Inl byComputing
                    )
                | Some shape =>
                  let notOrigin: next ≠ origin := same =>
                    Option.noneNotSome shape (Eq.trans originBare.flipped (rewrite <- same then found))
                  let (present, onward, inner, ends, rest, isLonger) :=
                    followStepOf shapeAt
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape _
                      stepped
                      notStart
                      jump
                      found
                      chained
                  let (innerLength, isOpen, counted) := openLongerBy inner 1 origin side length (rewrite <- isLonger)
                  let restOpen: follow shapeAt (chainEnds known) start next onward (unvisited.remove next)
                    = Some (OpenAt origin side innerLength) :=
                    rewrite <- isOpen then rest
                  let (beyond, backNext, stepOn, freshBeyond, fromOrigin, shrinksNext, lastNext) :=
                    plainBack shapes known shapeAt start origin next onward
                      (unvisited.remove next)
                      side
                      innerLength
                      later
                      knownIn
                      shapeIn
                      originOut
                      restOpen
                      fresh
                      [decreasing := Set.removeSmaller unvisited next present]
                  let backStep := stepOpposite next onward beyond stepOn
                  let plainFound := shapeIn next shape found
                  let backEnds: shape.otherEnd onward.opposite.opposite = Some leaving.opposite :=
                    rewrite oppositeOpposite onward then otherEndFlip shape leaving.opposite onward ends
                  let (inBack, freshNext) :=
                    freshStep shapes origin beyond next onward.opposite leaving.opposite backNext shape freshBeyond
                        backStep notOrigin plainFound backEnds
                  (
                    next,
                    backNext.remove next,
                    stepped,
                    freshNext,
                    trail walked =>
                      let whole :=
                        fromOrigin
                          (trail.longer 1)
                          (followStep shapes.get Map.empty origin beyond next onward.opposite leaving.opposite backNext
                              shape trail backStep notOrigin byComputing plainFound inBack backEnds walked)
                      let sum: 1 + innerLength = length := arithmetic
                      rewrite longerTwice, sum at whole then whole,
                    Set.subsetTrans (backNext.remove next) backNext later (inRemoved backNext next) shrinksNext,
                    Inr (last lastStep =>
                      match lastNext with
                        | Inl zero =>
                          let (nextStep, isSide) :=
                            openZero shapeAt known start next onward
                              (unvisited.remove next)
                              origin
                              side
                              (rewrite <- zero then restOpen)
                          let isNext: last = next :=
                            Option.someInjective
                              (Eq.trans lastStep.flipped (rewrite isSide then stepOpposite next onward origin nextStep))
                          rewrite isNext then notInRemove backNext next
                        | Inr gone => outRemove backNext next last (gone last lastStep))
                  )

--| A walk that stops open at a gap reached it from a tile on its side.
theorem openBack ∀ (shapeAt: Position → Option Shape) (known: Map Position Shape) (start at: Position)
    (leaving: Direction) (unvisited: Set Position) (gap: Position) (side: Direction) (length: Nat)
    (walked: follow shapeAt (chainEnds known) start at leaving unvisited = Some (OpenAt gap side length)):
    ∃ (last: Position) => gap.step side = Some last
    decreasing unvisited.size
:=
  match stepped: at.step leaving with
    | None => (followNoStepAny shapeAt (chainEnds known) start at leaving unvisited _ stepped walked).impossible
    | Some next =>
      match DecEq.split next start with
        | Inl same =>
          (followCloseOpen shapeAt
            (chainEnds known)
            start
            at
            gap
            leaving
            side
            unvisited
            length
            (rewrite <- same then stepped)
            walked).impossible
        | Inr notStart =>
          match jump: (chainEnds known).get { tile = next, towards = leaving.opposite } with
            | Some far =>
              let (present, inner, rest, isLonger) :=
                followJumpOf shapeAt
                  (chainEnds known)
                  start
                  at
                  next
                  leaving
                  unvisited
                  far _
                  stepped
                  notStart
                  jump
                  walked
              let (innerLength, isOpen, _) := openLongerBy inner far.length gap side length (rewrite <- isLonger)
              openBack shapeAt known start far.tile far.towards
                (unvisited.remove next)
                gap
                side
                innerLength
                (rewrite <- isOpen then rest)
                [decreasing := Set.removeSmaller unvisited next present]
            | None =>
              match found: shapeAt next with
                | None =>
                  let (isGap, isSide, _) :=
                    openSame next gap leaving.opposite side 0 length
                      (Eq.trans
                        (followGapOf shapeAt
                          (chainEnds known)
                          start
                          at
                          next
                          leaving
                          unvisited
                          stepped
                          notStart
                          jump
                          found).flipped
                        walked)
                  (at, rewrite <- isGap, <- isSide then stepOpposite at leaving next stepped)
                | Some shape =>
                  let (present, onward, inner, _, rest, isLonger) :=
                    followStepOf shapeAt
                      (chainEnds known)
                      start
                      at
                      next
                      leaving
                      unvisited
                      shape _
                      stepped
                      notStart
                      jump
                      found
                      walked
                  let (innerLength, isOpen, _) := openLongerBy inner 1 gap side length (rewrite <- isLonger)
                  openBack shapeAt known start next onward
                    (unvisited.remove next)
                    gap
                    side
                    innerLength
                    (rewrite <- isOpen then rest)
                    [decreasing := Set.removeSmaller unvisited next present]

-- What the walks show

--| A walk with chains from a tile that closes into a loop closes the same loop as the plain walk
--| over a map extending its shapes, and is no longer than what it may visit, the plain map's
--| tiles all among them.
theorem loopBound ∀ (shapes known: Map Position Shape) (shapeAt: Position → Option Shape) (start: Position)
    (shape: Shape) (length: Nat) (unvisited: Set Position)
    (knownIn: Within known shapes)
    (shapeIn: ∀ (position: Position) (other: Shape) => shapeAt position = Some other → shapes.get position = Some other)
    (startOut: known.get start = None)
    (inside: ∀ (position: Position) (other: Shape) => shapes.get position = Some other → position ∈ unvisited)
    (found: shapes.get start = Some shape)
    (chained: follow shapeAt (chainEnds known) start start shape.ends.one unvisited = Some (Loop length)):
    length ≤ unvisited.size ∧ follow shapes.get Map.empty start start shape.ends.one unvisited = Some (Loop length) :=
  let plain :=
    chainedLoopPlain shapes known shapeAt start start shape.ends.one unvisited unvisited length knownIn shapeIn startOut
      (freshStart shapes start shape.ends.one unvisited shape inside found (endsOneConnects shape))
      chained
  let (rest, walked) :=
    followLoop shapes start start shape.ends.one unvisited length shape found
      (endsOneConnects shape)
      (Inl byComputing)
      plain
  let inRest: start ∈ rest := match c: rest.contains start with
    | True => c
    | False =>
      ((walked.visited start (inside start shape found) (missingOf rest start c)).notStart byComputing).impossible
  let _ := Set.sizePositive rest start inRest
  let _ := walked.counted
  (arithmetic, plain)

--| Two walks with chains from a tile, out of its two ends, that both stop open at one gap: a plain
--| walk from the gap, over a map giving the gap a shape that joins their sides, goes back along
--| the first, through the tile and along the second, closing at the gap. The two walks reach the
--| gap from different sides.
theorem loopThroughGap ∀ (shapes known: Map Position Shape) (shapeAt: Position → Option Shape) (tile gap: Position)
    (shape closing: Shape) (oneEnd otherEnd side otherSide: Direction)
    (length otherLength: Nat) (unvisited oneWay otherWay: Set Position)
    (knownIn: Within known shapes)
    (shapeIn: ∀ (position: Position) (other: Shape) => shapeAt position = Some other → shapes.get position = Some other)
    (gapOut: known.get gap = None)
    (inside: ∀ (position: Position) (other: Shape) => shapes.get position = Some other → position ∈ unvisited)
    (tileFound: shapeAt tile = Some shape)
    (tileEnds: shape.otherEnd oneEnd = Some otherEnd)
    (gapFound: shapes.get gap = Some closing)
    (connectsSide: Connects closing side)
    (connectsOther: Connects closing otherSide)
    (one: follow shapeAt (chainEnds known) tile tile oneEnd oneWay = Some (OpenAt gap side length))
    (other: follow shapeAt (chainEnds known) tile tile otherEnd otherWay = Some (OpenAt gap otherSide otherLength)):
    follow shapes.get Map.empty gap gap side unvisited = Some (Loop (otherLength + 1 + 1 + length))
      ∧ side ≠ otherSide :=
  let (back, firstBack, stepped, freshBack, fromGap, _, lastOne) :=
    plainBack shapes known shapeAt tile gap tile oneEnd oneWay side length unvisited knownIn shapeIn gapOut one
      (freshStart shapes gap side unvisited closing inside gapFound connectsSide)
  let backStep := stepOpposite tile oneEnd back stepped
  let gapBare := openGapMissing shapeAt known tile tile oneEnd oneWay gap side length one
  let notGap: tile ≠ gap := same => Option.noneNotSome shape (Eq.trans gapBare.flipped (rewrite <- same then tileFound))
  let tileShape := shapeIn tile shape tileFound
  let tileBack: shape.otherEnd oneEnd.opposite.opposite = Some otherEnd := rewrite oppositeOpposite oneEnd then tileEnds
  let (tileIn, freshTile) :=
    freshStep shapes gap back tile oneEnd.opposite otherEnd firstBack shape freshBack backStep notGap tileShape tileBack
  let (closes, lastOther) :=
    chainedOpenClose shapes known shapeAt tile gap tile otherEnd otherWay
      (firstBack.remove tile)
      otherSide
      otherLength
      closing
      knownIn
      shapeIn
      gapOut
      gapFound
      connectsOther
      freshTile
      other
  let (_, _, ends) := (otherEndSome shape oneEnd otherEnd).forward tileEnds
  (
    fromGap
      ((Loop (otherLength + 1)).longer 1)
      (followStep shapes.get Map.empty gap back tile oneEnd.opposite otherEnd firstBack shape
        (Loop (otherLength + 1))
        backStep
        notGap
        byComputing
        tileShape
        tileIn
        tileBack
        closes),
    same =>
      match lastOne, lastOther with
        | Inr gone, Inr held =>
          let (last, lastStep) := openBack shapeAt known tile tile oneEnd oneWay gap side length one
          gone last lastStep (inRemoved firstBack tile last (held last (rewrite <- same then lastStep)))
        | Inl zero, Inr held =>
          let (toGap, isSide) := openZero shapeAt known tile tile oneEnd oneWay gap side (rewrite <- zero then one)
          let fromGapStep: gap.step otherSide = Some tile :=
            rewrite <- same, isSide then stepOpposite tile oneEnd gap toGap
          notInRemove firstBack tile (held tile fromGapStep)
        | Inr gone, Inl zero =>
          let (toGap, isSide) :=
            openZero shapeAt known tile tile otherEnd otherWay gap otherSide (rewrite <- zero then other)
          let fromGapStep: gap.step side = Some tile := rewrite same, isSide then stepOpposite tile otherEnd gap toGap
          gone tile fromGapStep tileIn
        | Inl zero, Inl otherZero =>
          let (toGap, isSide) := openZero shapeAt known tile tile oneEnd oneWay gap side (rewrite <- zero then one)
          let (otherToGap, isOtherSide) :=
            openZero shapeAt known tile tile otherEnd otherWay gap otherSide (rewrite <- otherZero then other)
          let sameEnd: oneEnd = otherEnd := stepSame tile gap oneEnd otherEnd toGap otherToGap
          ends sameEnd
  )
