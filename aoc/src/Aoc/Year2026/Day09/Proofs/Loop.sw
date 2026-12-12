--| The loop check against the spec: `isSingleLoop` accepts exactly the joined traces, at least one,
--| that form one connected circuit.

namespace Aoc.Year2026.Day09.Proofs.Loop
import Aoc.Year2026.Day09 (..)
import Aoc.Year2026.Day09.Spec (Connects, Joined, Linked, MeetsTowards)
import Aoc.Common (Direction, Position)
import Aoc.Common.Proofs (directionOfStep, directionTo, oppositeOpposite, stepAdjacent, stepOpposite)
import Std (Bool, DecEq, Eq, Map, Nat, Option, Relation, Set, Void)

theorem oppositeDiffers ∀ (direction: Direction): direction.opposite ≠ direction := cases direction

theorem connectsMeans ∀ (shape: Shape) (direction: Direction):
    shape.connects direction = True ↔ Connects shape direction :=
  cases

theorem otherEndSome ∀ (shape: Shape) (arrivedFrom onward: Direction):
    shape.otherEnd arrivedFrom = Some onward
      ↔ Connects shape arrivedFrom ∧ Connects shape onward ∧ arrivedFrom ≠ onward :=
  cases

theorem otherEndOfConnects ∀ (shape: Shape) (arrivedFrom: Direction)
    (connects: Connects shape arrivedFrom)
    (none: shape.otherEnd arrivedFrom = None):
    Void :=
  cases shape then match connects with | Inl same | Inr same => rewrite same at none then cases

--| A shape connects towards exactly two directions: any two different ones it connects are all.
theorem twoEnds ∀ (shape: Shape) (one other direction: Direction)
    (connectsOne: Connects shape one)
    (connectsOther: Connects shape other)
    (different: one ≠ other)
    (connects: Connects shape direction):
    direction = one ∨ direction = other :=
  cases shape then cases

theorem stepNotSelf ∀ (position: Position) (direction: Direction)
    (stepped: position.step direction = Some position):
    Void :=
  let near := stepAdjacent position direction position stepped
  match near with
    | Inl (_, Inl wider) | Inl (_, Inr wider) | Inr (_, Inl wider) | Inr (_, Inr wider) => arithmetic [wider.read]

--| Each end of the trace at `position` meets a trace that connects back.
def EndsMet (shapes: Map Position Shape) (position: Position): Prop :=
  ∀ (shape: Shape) (direction: Direction) => shapes.get position = Some shape
    → Connects shape direction
    → MeetsTowards shapes position direction

theorem loopLonger ∀ (trail: Trail) (length: Nat)
    (longer: Some (trail.longer 1) = Some (Loop length)):
    ∃ (inner: Nat) => trail = Loop inner ∧ length = inner + 1 :=
  match trail with | Loop inner => (inner, byComputing, cases)

theorem notInRemove ∀ (set: Set Position) (key: Position) (held: key ∈ set.remove key): Void :=
  Bool.falseNotTrue (Eq.trans (Set.containsRemove set key).flipped held)

--| What `follow` shows about a tile it walked through and took out of the unvisited set, where
--| `rest` is what the walk left unvisited and `at` is where this part of the walk began.
type Visited (shapes: Map Position Shape) (start at: Position) (rest: Set Position) (position: Position): Prop = {
  notStart: position ≠ start,
  endsMet: EndsMet shapes position,
  reached: Relation.Reaches (Linked shapes) at position,
  --| Every tile linked to it was walked through too, or is the start.
  linksOut: ∀ (other: Position) => Linked shapes position other → other ∉ rest ∨ other = start
}

--| How a walk closes at `start`: the start's trace connects towards `closer`, where it meets the
--| walk's last tile.
type Closing (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (unvisited rest: Set
    Position) (closer: Direction) (startsAs: Shape): Prop = {
  found: shapes.get start = Some startsAs,
  connects: Connects startsAs closer,
  meets: MeetsTowards shapes start closer,
  --| A walk from the start doesn't come back along the way it left.
  turns: at = start → closer ≠ leaving,
  --| The last tile is where this part of the walk began, or one it walked through.
  closedBy: ∀ (last: Position) => start.step closer = Some last
    → (last = at ∧ closer = leaving.opposite) ∨ (last ∈ unvisited ∧ last ∉ rest)
}

--| What a walk from `at` that `follow` closes into a loop of `length` tiles shows, where `rest` is
--| what it leaves of `unvisited`.
type Walked (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (unvisited: Set
    Position) (length: Nat) (rest: Set Position): Prop = {
  meets: MeetsTowards shapes at leaving,
  counted: rest.size + length = unvisited.size + 1,
  within: rest ⊆ unvisited,
  visited: ∀ (position ∈ unvisited) => position ∉ rest → Visited shapes start at rest position,
  --| The tile the walk goes on to was walked through, or is the start.
  onward: ∀ (next: Position) => at.step leaving = Some next → next ∉ rest ∨ next = start,
  closing: ∃ (closer: Direction) (startsAs: Shape) => Closing shapes start at leaving unvisited rest closer startsAs
}

--| A walk that `follow` closes into a loop takes each tile it passes out of `unvisited` once,
--| leaving each one's ends met by the tiles before and after it.
--| Proof idea: induction along `follow` (on `unvisited.size`); each step adds the tile it enters
--| to what the rest of the walk shows, its two ends being the way in and the way on.
theorem followLoop ∀ (shapes: Map Position Shape) (start at: Position) (leaving: Direction) (unvisited: Set Position)
    (length: Nat) (shape: Shape)
    (atShape: shapes.get at = Some shape)
    (connects: Connects shape leaving)
    (placed: at = start ∨ at ∉ unvisited)
    (closes: follow shapes.get Map.empty start at leaving unvisited = Some (Loop length)):
    ∃ (rest: Set Position) => Walked shapes start at leaving unvisited length rest
    decreasing unvisited.size
:=
  rewrite follow.unfold at closes then
    match stepped: at.step leaving with
      | Some next =>
        match isStart: next == start with
          | True =>
            let same: next = start := DecEq.sound isStart
            match startShape: shapes.get start with
              | Some startsAs =>
                match backs: startsAs.connects leaving.opposite with
                  | True =>
                    let one: length = 1 := cases
                    let arrived := (connectsMeans startsAs leaving.opposite).forward backs
                    let back: start.step leaving.opposite = Some at :=
                      stepOpposite at leaving start (rewrite <- same then stepped)
                    (
                      unvisited,
                      {
                        meets = (next, startsAs, stepped, rewrite same then startShape, arrived),
                        counted = arithmetic,
                        within = (position held => held),
                        visited = (position held missing => (missing held).impossible),
                        onward = (other found =>
                          Inr (rewrite <- Option.someInjective (Eq.trans stepped.flipped found) then same)),
                        closing = (
                          leaving.opposite,
                          startsAs,
                          {
                            found = startShape,
                            connects = arrived,
                            meets = (at, shape, back, atShape, rewrite oppositeOpposite leaving then connects),
                            turns = (_ => oppositeDiffers leaving),
                            closedBy = (last found =>
                              Inl (Option.someInjective (Eq.trans found.flipped back), byComputing))
                          }
                        )
                      }
                    )
          | False =>
            let notStart: next ≠ start := DecEq.soundFalse next start isStart
            match nextShape: shapes.get next with
              | Some nextAs =>
                match present: unvisited.contains next with
                  | True =>
                    match ends: nextAs.otherEnd leaving.opposite with
                      | Some onward =>
                        match rest: follow shapes.get Map.empty start next onward (unvisited.remove next) with
                          | Some trail =>
                            let (inner, isLoop, longer) := loopLonger trail length closes
                            let arrived := (otherEndSome nextAs leaving.opposite onward).forward ends
                            let (entered, leaves, turned) := arrived
                            let (restSet, walked) :=
                              followLoop shapes start next onward
                                (unvisited.remove next)
                                inner
                                nextAs
                                nextShape
                                leaves
                                (Inr (notInRemove unvisited next))
                                (rewrite <- isLoop then rest)
                                [decreasing := Set.removeSmaller unvisited next present]
                            let link: Linked shapes at next :=
                              (leaving, shape, stepped, atShape, connects, (next, nextAs, stepped, nextShape, entered))
                            let back: next.step leaving.opposite = Some at := stepOpposite at leaving next stepped
                            let outside: ∀ (position: Position) => position ∉ unvisited.remove next
                              → position ∉ restSet :=
                              position missing held => missing (walked.within position held)
                            let atOutside: at ∉ restSet ∨ at = start := match placed with
                              | Inl atStart => Inr atStart
                              | Inr missing =>
                                Inl (outside at (held => missing (Set.containsOfRemove unvisited next at held)))
                            let nextVisited: Visited shapes start at restSet next := {
                              notStart,
                              endsMet = (nextAs2 direction found towards =>
                                let sameShape: nextAs2 = nextAs :=
                                  Option.someInjective (Eq.trans found.flipped nextShape)
                                match twoEnds nextAs leaving.opposite onward direction entered leaves turned
                                  (rewrite <- sameShape then towards) with
                                  | Inl isBack =>
                                    rewrite isBack then
                                      (at, shape, back, atShape, rewrite oppositeOpposite leaving then connects)
                                  | Inr isOnward => rewrite isOnward then walked.meets),
                              reached = Relation.reachesSingle (Linked shapes) link,
                              linksOut = (other (direction, nextAs2, step, found, towards, _) =>
                                let sameShape: nextAs2 = nextAs :=
                                  Option.someInjective (Eq.trans found.flipped nextShape)
                                match twoEnds nextAs leaving.opposite onward direction entered leaves turned
                                  (rewrite <- sameShape then towards) with
                                  | Inl isBack =>
                                    let isAt: other = at :=
                                      Option.someInjective (Eq.trans step.flipped (rewrite isBack then back))
                                    rewrite isAt then atOutside
                                  | Inr isOnward => walked.onward other (rewrite <- isOnward then step))
                            }
                            (
                              restSet,
                              {
                                meets = (next, nextAs, stepped, nextShape, entered),
                                counted = arithmetic [
                                  walked.counted,
                                  Set.sizeRemovePresent unvisited next present,
                                  Set.sizePositive unvisited next present
                                ],
                                within = (position held =>
                                  Set.containsOfRemove unvisited next position (walked.within position held)),
                                visited = (position held missing =>
                                  if same: position = next then rewrite same then nextVisited
                                  else
                                    let later :=
                                      walked.visited position
                                        (rewrite Set.containsRemoveOther unvisited next position same then held)
                                        missing
                                    {
                                      notStart = later.notStart,
                                      endsMet = later.endsMet,
                                      reached = Relation.reachesHead (Linked shapes) link later.reached,
                                      linksOut = later.linksOut
                                    }),
                                onward = (other found =>
                                  let isNext: next = other := Option.someInjective (Eq.trans stepped.flipped found)
                                  Inl (rewrite <- isNext then outside next (notInRemove unvisited next))),
                                closing = (match walked.closing with
                                  | (closer, startsAs, closing) => (
                                    closer,
                                    startsAs,
                                    {
                                      found = closing.found,
                                      connects = closing.connects,
                                      meets = closing.meets,
                                      turns = (atStart sameWay =>
                                        let toNext: start.step closer = Some next :=
                                          rewrite sameWay, <- atStart then stepped
                                        match closing.closedBy next toNext with
                                          | Inl (_, reversed) =>
                                            let undone: onward = leaving.opposite :=
                                              rewrite <- oppositeOpposite onward, <- reversed, sameWay
                                            turned undone.flipped
                                          | Inr (held, _) => notInRemove unvisited next held),
                                      closedBy = (last found =>
                                        match closing.closedBy last found with
                                          | Inl (isNext, _) => Inr (
                                            rewrite isNext then present,
                                            rewrite isNext then outside next (notInRemove unvisited next)
                                          )
                                          | Inr (held, missing) =>
                                            Inr (Set.containsOfRemove unvisited next last held, missing))
                                    }
                                  ))
                              }
                            )

--| Under `Joined`, a walk from `at` closes into a loop: it always finds a trace connecting back, and
--| never comes back to a tile it took out of `unvisited` other than the start. `closed` says the
--| tiles taken out are linked only to each other and the start, apart from where the walk goes on
--| from `at`; `fresh` that it doesn't go on to one of them.
--| Proof idea: induction along `follow` (on `unvisited.size`). A tile the walk enters has two ends,
--| the way in and the way on, so the tiles linked to it are `at` and the next one; a tile taken out
--| before that linked back to the next one would make that tile `at` itself, entered the way the walk
--| leaves it.
theorem followCloses ∀ (shapes: Map Position Shape) (start at: Position) (leaving: Direction)
    (unvisited: Set Position) (shape: Shape)
    (joined: Joined shapes)
    (atShape: shapes.get at = Some shape)
    (connects: Connects shape leaving)
    (placed: at = start ∨ at ∉ unvisited)
    (closed: ∀ (position other: Position) => position ∈ shapes
      → position ∉ unvisited
      → Linked shapes position other
      → other ∉ unvisited ∨ other = start ∨ (position = at ∧ at.step leaving = Some other))
    (fresh: ∀ (position ∈ shapes) => position ∉ unvisited → at.step leaving ≠ Some position):
    ∃ (length: Nat) => follow shapes.get Map.empty start at leaving unvisited = Some (Loop length)
    decreasing unvisited.size
:=
  let (next, nextAs, stepped, nextShape, entered) := (joined at shape leaving atShape).forward connects
  rewrite follow.unfold, stepped then
    match isStart: next == start with
      | True =>
        let same: next = start := DecEq.sound isStart
        let backs := (connectsMeans nextAs leaving.opposite).backward entered
        (1, rewrite <- same, nextShape, backs)
      | False =>
        let notStart: next ≠ start := DecEq.soundFalse next start isStart
        let nextHeld: next ∈ shapes := Map.containsOfGet shapes next nextAs nextShape
        rewrite nextShape then
          match present: unvisited.contains next with
            | False =>
              (fresh next nextHeld (held => Bool.falseNotTrue (Eq.trans present.flipped held)) stepped).impossible
            | True =>
              match ends: nextAs.otherEnd leaving.opposite with
                | None => (otherEndOfConnects nextAs leaving.opposite entered ends).impossible
                | Some onward =>
                  let (_, leaves, turned) := (otherEndSome nextAs leaving.opposite onward).forward ends
                  let back: next.step leaving.opposite = Some at := stepOpposite at leaving next stepped
                  let stillOut: ∀ (position: Position) => position ∉ unvisited → position ∉ unvisited.remove next :=
                    position missing held => missing (Set.containsOfRemove unvisited next position held)
                  let wasOut: ∀ (position: Position) => position ≠ next
                    → position ∉ unvisited.remove next
                    → position ∉ unvisited :=
                    position other missing held =>
                      missing (rewrite Set.containsRemoveOther unvisited next position other then held)
                  let closedOn: ∀ (position other: Position) => position ∈ shapes
                    → position ∉ unvisited.remove next
                    → Linked shapes position other
                    → other ∉ unvisited.remove next
                      ∨ other = start
                      ∨ (position = next ∧ next.step onward = Some other) :=
                    position other held missing link =>
                      if same: position = next then
                        let (direction, nextAs2, step, found, towards, _) := link
                        let sameShape: nextAs2 = nextAs :=
                          Option.someInjective (Eq.trans found.flipped (rewrite same then nextShape))
                        match twoEnds nextAs leaving.opposite onward direction entered leaves turned
                          (rewrite <- sameShape then towards) with
                          | Inl isBack =>
                            let isAt: other = at :=
                              Option.someInjective (Eq.trans step.flipped (rewrite isBack, same then back))
                            match placed with
                              | Inl atStart => Inr (Inl (rewrite isAt then atStart))
                              | Inr atOut => Inl (rewrite isAt then stillOut at atOut)
                          | Inr isOnward => Inr (Inr (same, rewrite <- isOnward, <- same then step))
                      else
                        match closed position other held (wasOut position same missing) link with
                          | Inl otherOut => Inl (stillOut other otherOut)
                          | Inr (Inl otherStart) => Inr (Inl otherStart)
                          | Inr (Inr (_, toOther)) =>
                            let isNext: next = other := Option.someInjective (Eq.trans stepped.flipped toOther)
                            Inl (rewrite <- isNext then notInRemove unvisited next)
                  let freshOn: ∀ (position ∈ shapes) => position ∉ unvisited.remove next
                    → next.step onward ≠ Some position :=
                    position held missing step =>
                      if same: position = next then stepNotSelf next onward (rewrite same at step then step)
                      else
                        let (neighbour, other, step2, found, towards) :=
                          (joined next nextAs onward nextShape).forward leaves
                        let isPosition: neighbour = position := Option.someInjective (Eq.trans step2.flipped step)
                        let backStep: position.step onward.opposite = Some next :=
                          stepOpposite next onward position step
                        let link: Linked shapes position next := (
                          onward.opposite,
                          other,
                          backStep,
                          rewrite <- isPosition then found,
                          towards,
                          (next, nextAs, backStep, nextShape, rewrite oppositeOpposite onward then leaves)
                        )
                        match closed position next held (wasOut position same missing) link with
                          | Inl nextOut => nextOut present
                          | Inr (Inl nextStart) => notStart nextStart
                          | Inr (Inr (isAt, toNext)) =>
                            let sameWay: onward.opposite = leaving := calc onward.opposite
                              _ = directionTo at next :=
                                (directionOfStep at onward.opposite next (rewrite <- isAt then backStep)).flipped
                              _ = leaving := directionOfStep at leaving next toNext
                            turned (rewrite <- sameWay, oppositeOpposite onward)
                  let (inner, rest) :=
                    followCloses shapes start next onward
                      (unvisited.remove next)
                      nextAs
                      joined
                      nextShape
                      leaves
                      (Inr (notInRemove unvisited next))
                      closedOn
                      freshOn
                      [decreasing := Set.removeSmaller unvisited next present]
                  (inner + 1, rewrite rest)

--| Traces whose every end meets a trace connecting back are joined: a trace that connects back
--| towards one has that end met in turn, by the one it connects back to.
theorem joinedOfEndsMet ∀ (shapes: Map Position Shape)
    (met: ∀ (position ∈ shapes) => EndsMet shapes position):
    Joined shapes :=
  position shape direction found =>
    {
      forward = connects => met position (Map.containsOfGet shapes position shape found) shape direction found connects,
      backward = meetsThere =>
        let (neighbour, other, step, got, back) := meetsThere
        let (returned, again, stepBack, gotBack, towards) :=
          met neighbour (Map.containsOfGet shapes neighbour other got) other direction.opposite got back
        let isPosition: returned = position :=
          Option.someInjective (Eq.trans stepBack.flipped (stepOpposite position direction neighbour step))
        let sameShape: again = shape := Option.someInjective (Eq.trans gotBack.flipped (rewrite isPosition then found))
        rewrite <- sameShape, <- oppositeOpposite direction then towards
    }

theorem linkedSymmetric ∀ (shapes: Map Position Shape): Relation.Symmetric (Linked shapes) := position other link =>
  let (direction, shape, step, found, connects, (neighbour, otherAs, step2, got, back)) := link
  let isOther: neighbour = other := Option.someInjective (Eq.trans step2.flipped step)
  let backStep: other.step direction.opposite = Some position := stepOpposite position direction other step
  (
    direction.opposite,
    otherAs,
    backStep,
    rewrite <- isOther then got,
    back,
    (position, shape, backStep, found, rewrite oppositeOpposite direction then connects)
  )

--| The tile a link leads to holds a trace.
theorem linkedHeld ∀ (shapes: Map Position Shape) (position other: Position)
    (link: Linked shapes position other):
    other ∈ shapes :=
  let (direction, _, step, _, _, (neighbour, otherAs, step2, got, _)) := link
  let isOther: neighbour = other := Option.someInjective (Eq.trans step2.flipped step)
  Map.containsOfGet shapes other otherAs (rewrite <- isOther then got)

theorem lengthMapValues ∀ (f: Shape → ()) (entries: List (Position, Shape)):
    (Map.Spec.mapValues f entries).length = entries.length :=
  match entries with
    | [] => byComputing
    | [(key, value), ..rest] => rewrite lengthMapValues f rest

theorem keySetSize ∀ (shapes: Map Position Shape): shapes.keySet.size = shapes.size := calc shapes.keySet.size
  _ = (Map.toList (Map.map shapes (value => ()))).length := Map.sizeToList (Map.map shapes (value => ()))
  _ = (Map.Spec.mapValues (value => ()) (Map.toList shapes)).length := rewrite Map.toListMap (value => ()) shapes
  _ = (Map.toList shapes).length := lengthMapValues (value => ()) (Map.toList shapes)
  _ = shapes.size := (Map.sizeToList shapes).flipped

theorem inKeySet ∀ (shapes: Map Position Shape) (position: Position)
    (held: position ∈ shapes):
    position ∈ shapes.keySet :=
  rewrite Map.containsKeySet shapes position then held

theorem heldOfKeySet ∀ (shapes: Map Position Shape) (position: Position)
    (held: position ∈ shapes.keySet):
    position ∈ shapes :=
  rewrite Map.containsKeySet shapes position at held then held

theorem minFound ∀ (shapes: Map Position Shape) (start: Position) (shape: Shape)
    (least: shapes.min = Some (start, shape)):
    shapes.get start = Some shape :=
  match entries: Map.toList shapes with
    | [] => rewrite Map.minToList shapes, entries at least then cases
    | [first, ..rest] =>
      let head: Some first = Some (start, shape) := rewrite Map.minToList shapes, entries at least then least
      let isFirst := Option.someInjective head
      (Map.memToList shapes start shape).forward (rewrite <- isFirst, entries then Inl byComputing)

theorem minSome ∀ (shapes: Map Position Shape) (position: Position)
    (held: position ∈ shapes):
    ∃ (start: Position) (shape: Shape) => shapes.min = Some (start, shape) :=
  let (value, found) := Map.getOfContains shapes position held
  let member := (Map.memToList shapes position value).backward found
  match entries: Map.toList shapes with
    | [(start, shape), ..rest] => (start, shape, rewrite Map.minToList shapes, entries)

theorem missingOf ∀ (set: Set Position) (key: Position) (left: set.contains key = False): key ∉ set := held =>
  Bool.falseNotTrue (Eq.trans left.flipped held)

--| A set of one key holds no other.
theorem onlyMember ∀ (set: Set Position) (key other: Position)
    (one: set.size = 1)
    (held: key ∈ set)
    (otherHeld: other ∈ set):
    other = key :=
  if same: other = key then same
  else
    let left: other ∈ set.remove key := rewrite Set.containsRemoveOther set key other same then otherHeld
    Void.impossible (arithmetic [Set.sizeRemovePresent set key held, Set.sizePositive (set.remove key) other left])

--| A set holding a key and nothing else has one key.
theorem sizeOne ∀ (set: Set Position) (key: Position)
    (held: key ∈ set)
    (only: ∀ (other ∈ set) => other = key):
    set.size = 1 :=
  let removed := Set.sizeRemovePresent set key held
  let some := Set.sizePositive set key held
  match left: (set.remove key).size with
    | Zero => arithmetic
    | Succ _ =>
      let (other, inLeft) := Set.memOfNotEmpty (set.remove key) (rewrite left)
      let isKey := only other (Set.containsOfRemove set key other inLeft)
      Void.impossible (notInRemove set key (rewrite isKey at inLeft then inLeft))

--| A shape's first end is where the walk from it starts.
theorem endsOneConnects ∀ (shape: Shape): Connects shape shape.ends.one := cases

theorem isSingleLoopSound ∀ (shapes: Map Position Shape)
    (accepted: isSingleLoop shapes = True):
    Joined shapes
      ∧ (∃ (position: Position) => position ∈ shapes)
      ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b :=
  match least: shapes.min with
    | Some (start, startsAs) =>
      match closes: follow shapes.get Map.empty start start startsAs.ends.one shapes.keySet with
        | Some (Loop length) =>
          let sized: Some length = Some shapes.size := DecEq.sound accepted
          let found := minFound shapes start startsAs least
          let startHeld := Map.containsOfGet shapes start startsAs found
          let (rest, walked) :=
            followLoop shapes start start startsAs.ends.one shapes.keySet length startsAs found
              (endsOneConnects startsAs)
              (Inl byComputing)
              closes
          let one: rest.size = 1 := arithmetic [walked.counted, keySetSize shapes, Option.someInjective sized]
          let startLeft: start ∈ rest := match left: rest.contains start with
            | True => left
            | False =>
              ((walked.visited start (inKeySet shapes start startHeld) (missingOf rest _ left)).notStart
                  byComputing).impossible
          let onlyStart: ∀ (position ∈ rest) => position = start := position held =>
            onlyMember rest start position one startLeft held
          let (closer, startsAs2, closing) := walked.closing
          let sameShape: startsAs2 = startsAs := Option.someInjective (Eq.trans closing.found.flipped found)
          let startMet: EndsMet shapes start := shape direction got connects =>
            let isStartsAs: shape = startsAs := Option.someInjective (Eq.trans got.flipped found)
            match twoEnds startsAs startsAs.ends.one closer direction
              (endsOneConnects startsAs)
              (rewrite <- sameShape then closing.connects)
              (same => closing.turns byComputing same.flipped)
              (rewrite <- isStartsAs then connects) with
              | Inl isOne => rewrite isOne then walked.meets
              | Inr isCloser => rewrite isCloser then closing.meets
          let fromStart: ∀ (position ∈ shapes) => Relation.Reaches (Linked shapes) start position := position held =>
            match left: rest.contains position with
              | True => rewrite onlyStart position left then Relation.reachesRefl (Linked shapes) start
              | False => (walked.visited position (inKeySet shapes position held) (missingOf rest _ left)).reached
          (
            joinedOfEndsMet shapes (position held =>
              match left: rest.contains position with
                | True => rewrite onlyStart position left then startMet
                | False => (walked.visited position (inKeySet shapes position held) (missingOf rest _ left)).endsMet),
            (start, startHeld),
            a b aHeld bHeld =>
              Relation.reachesTrans
                (Linked shapes)
                (Relation.reachesSymmetric (Linked shapes) (linkedSymmetric shapes) start a (fromStart a aHeld))
                (fromStart b bHeld)
          )
theorem isSingleLoopComplete ∀ (shapes: Map Position Shape)
    (joined: Joined shapes)
    (someTrace: ∃ (position: Position) => position ∈ shapes)
    (connected: ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b):
    isSingleLoop shapes = True :=
  let (position, held) := someTrace
  let (start, startsAs, least) := minSome shapes position held
  let found := minFound shapes start startsAs least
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
  rewrite least, closes, sized then DecEq.refl (Some shapes.size)
--| `isSingleLoop` accepts exactly the joined traces, at least one, that form one connected circuit.
--| Proof idea: `followLoop` says what a walk that closes shows: every tile it passes is taken out of
--| the unvisited set once, its ends met, reached from the start, and linked only to tiles walked
--| through. Its length is the map's size exactly when it passes every tile but the start. Forwards,
--| that gives `Joined` and connectivity; backwards, `followCloses` says the walk closes under
--| `Joined`, and the tiles it passes are closed under links, so connectivity puts every tile on it.
theorem isSingleLoopMeans ∀ (shapes: Map Position Shape):
    isSingleLoop shapes = True
      ↔ Joined shapes
        ∧ (∃ (position: Position) => position ∈ shapes)
        ∧ ∀ (a b: Position) => a ∈ shapes → b ∈ shapes → Relation.Reaches (Linked shapes) a b :=
  {
    forward = accepted => isSingleLoopSound shapes accepted,
    backward = (joined, someTrace, connected) => isSingleLoopComplete shapes joined someTrace connected
  }
