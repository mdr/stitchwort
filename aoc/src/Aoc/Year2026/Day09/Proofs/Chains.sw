--| Day 9's walks: `follow` along a completion with jumps along the chains of settled tiles, step by
--| step, and how it matches the walk with no chains through the whole repair.

namespace Aoc.Year2026.Day09.Proofs.Chains
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (..)
import Aoc.Year2026.Day09.Proofs.Loop (..)
import Aoc.Common (Direction, Grid, Position)
import Aoc.Common.Proofs (..)
import Std (Bool, DecEq, Eq, List, Map, Nat, Option, Relation, Set, Void)

--| The tiles that hold a trace, as `solvePart2` lists them.
def traceTiles (grid: Grid Tile): Set Position := (Board.ofGrid grid).unobstructedPositions.toSet

--| `known`'s traces are in `shapes`, with the same shapes.
def Within (known shapes: Map Position Shape): Prop :=
  ∀ (position: Position) (shape: Shape) => known.get position = Some shape → shapes.get position = Some shape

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
  let one := Set.sizeOneOf rest start startLeft onlyStart
  let sized: length = shapes.size := arithmetic [walked.counted, Map.keySetSize shapes]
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
