-- A handler that decides in a transaction and does more after it: the two parts
-- proved apart, and joined. The first is proved as `Sql.keeps` is, from the state
-- it began in; the second step by step, from any state. A file of its own, so
-- that only the proofs that use it load it. For a handler that calls another
-- service in between: KeepsCalling.sw.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Effect.Comp (Call)
import Sql.Answer (Known)
import Sql.Mark (Begin, Unmeant)
import Sql.Pieces (Last, Stuck)

--| [`Sql.piecesFrom`], whose last piece also says which transactions the program
--| left open, innermost first. A program made with [`Sql.transaction`] leaves
--| none, but nothing about the model says that of any program there is, and what
--| comes after one that did could go back to a state that nobody looked at.
def Sql.Stepping.endsFrom (prog: () → {Sql db} a): Sql.Pieces.World db → Sql.Pieces db (List db, a) :=
  handle prog() with
    | return answer => inside => Last inside.world.now (inside.world.kept, answer)
    | Sql.ask statement, resume =>
      .next (inside =>
        resume (Known inside.world.now inside.world.way) { inside |
          world = { inside.world | way = inside.world.way.asked }
        })
    | Sql.write write, resume =>
      .next (inside =>
        match write.apply inside.world.now with
          | Ok after => resume (Ok (Ok ())) { inside | world = { inside.world | now = after } }
          | Err clash => resume (Ok (Err clash)) inside)
    | Sql.add add, resume =>
      .next (inside =>
        match add.onModel inside.world.way inside.world.now with
          | Ok saved => resume (Ok (Ok saved.fst)) { inside |
            world = { inside.world | now = saved.snd, way = inside.world.way.next }
          }
          | Err clash => resume (Ok (Err clash)) { inside | world = { inside.world | way = inside.world.way.next } })
    | Sql.mark mark, resume => inside =>
      match mark with
        | Begin _ => inside.next (begun => resume (Ok ()) { begun | world = begun.world.marked mark })
        | Unmeant text => Stuck text
        | _ => resume (Ok ()) { inside | world = inside.world.marked mark }

--| Where the first part of a handler ends: with the rule kept and no transaction
--| open, and with `gives` true of what it gave, if it gave anything.
def Sql.Stepping.handed (rule: db → Prop) (gives: a → Prop) (left: db):
    (ended: (List db, Result (Result a r) Text)) → Prop
  | ([], Ok (Ok answer)) => rule left ∧ gives answer
  | ([], _) => rule left
  | _ => Void

--| The first part of a handler, such as a transaction that decides, keeps the
--| rule from the state `start` that it began in, and `gives` is true of what it
--| gives to the rest of the handler. It is the first half of a proof about a
--| handler that goes on after its transaction; the laws that take it are
--| [`Sql.keepsThenCalling`], for one that calls another service then, and
--| [`Sql.keepsThenSteps`].
--|
--| It is proved as [`Sql.keeps`] is, with the same `match`es: the start is the
--| state that was read, so what the transaction counted is still so where it
--| writes. In each case where the part ends without an answer, because it refused
--| or failed, the proof is that the rule holds. Where it gives an answer, the
--| proof is a pair: that, and `gives` of the answer. With nothing to say of the
--| answer let `gives` be `_ => Unit`, and the pair's second half `()`.
--|
--| `gives` isn't told the state, unlike the promise of [`Sql.keepsAnswering`]:
--| others may change the database before the rest of the handler uses it.
--|
--| It also says that the part leaves no transaction open, which a proof never
--| meets: with [`Sql.transaction`] it is so by computing.
def Sql.keepsGiving (rule: db → Prop) (gives: a → Prop) (start: db)
    (way: Sql.Way) (prog: () → {Sql db} Result (Result a r) Text):
    Prop :=
  (Sql.Stepping.endsFrom prog { world = { now = start, kept = [], way }, used = False }).Keeps rule
    (Sql.Stepping.handed rule gives)

--| For the proof of [`Sql.Stepping.goesOn`]: where a step has room in a piece, or
--| begins the next, so has another in its place.
theorem Sql.Pieces.World.nextGoesOn ∀ (inside: Sql.Pieces.World db) (one: Sql.Pieces.World db → Sql.Pieces db a)
    (other: Sql.Pieces.World db → Sql.Pieces db b) (rule: db → Prop) (ends: db → a → Prop) (last: db → b → Prop)
    (instead: ∀ (inside: Sql.Pieces.World db) => (one inside).Keeps rule ends → (other inside).Keeps rule last)
    (kept: (inside.next one).Keeps rule ends):
    (inside.next other).Keeps rule last :=
  match inside with
    | { world = { now, kept = [], way }, used = True } =>
      (kept.left, (later isRuled => instead _ (kept.right later isRuled)))
    | { world = { now, kept = [], way }, used = False } => instead _ kept
    | { world = { now, kept = [first, ..rest], way }, used = True } => instead _ kept
    | { world = { now, kept = [first, ..rest], way }, used = False } => instead _ kept

--| What a program does after its first part `prog`, from what the part comes to.
--| Proof idea: induction on `prog`, whose operations, and so whose pieces, are
--| the whole program's until it ends. There `after` takes over, in the middle
--| of the piece.
theorem Sql.Stepping.goesOn ∀ (rule: db → Prop) (ends: db → (List db, a) → Prop) (last: db → b → Prop)
    (prog: () → {Sql db} a) (rest: a → {Sql db} b)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (after: ∀ (inside: Sql.Pieces.World db) (answer: a) => ends inside.world.now (inside.world.kept, answer)
      → (Sql.piecesFrom (() => rest answer) inside).Keeps rule last) (inside: Sql.Pieces.World db)
    (kept: (Sql.Stepping.endsFrom prog inside).Keeps rule ends):
    (Sql.piecesFrom (() => rest (prog ())) inside).Keeps rule last :=
  match reify prog with
    | return x => after inside x kept
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Pieces.World.nextGoesOn inside _ _ rule ends last
            (on kept =>
              Sql.Stepping.goesOn rule ends last
                (() => k (Known on.world.now on.world.way))
                rest
                (later _)
                after _
                kept)
            kept
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Pieces.World.nextGoesOn inside _ _ rule ends last
            (on kept =>
              match write.apply on.world.now with
                | Ok _ => Sql.Stepping.goesOn rule ends last (() => k (Ok (Ok ()))) rest (later _) after _ kept
                | Err clash =>
                  Sql.Stepping.goesOn rule ends last (() => k (Ok (Err clash))) rest (later _) after _ kept)
            kept
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Pieces.World.nextGoesOn inside _ _ rule ends last
            (on kept =>
              match add.onModel on.world.way on.world.now with
                | Ok (key, _) => Sql.Stepping.goesOn rule ends last (() => k (Ok (Ok key))) rest (later _) after _ kept
                | Err clash =>
                  Sql.Stepping.goesOn rule ends last (() => k (Ok (Err clash))) rest (later _) after _ kept)
            kept
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => kept
            | Begin _ =>
              Sql.Pieces.World.nextGoesOn inside _ _ rule ends last
                (on kept => Sql.Stepping.goesOn rule ends last (() => k (Ok ())) rest (later _) after _ kept)
                kept
            | _ => Sql.Stepping.goesOn rule ends last (() => k (Ok ())) rest (later _) after _ kept

--| [`Sql.Stepping.goesOn`] from the beginning, for a handler whose first part may
--| refuse or fail. `rest` is all that comes of the handler, from what came of its
--| first part.
theorem Sql.Stepping.givingThen ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way]
    [first: () → {Throw r, Fail, Sql db} b] (rest: Result (Result b r) Text → {Sql db} a)
    (kept: Sql.keepsGiving rule gives start way (Sql.outcome first))
    (goesOn: ∀ (answer: b) (inside: Sql.Pieces.World db) => gives answer
      → inside.world.Ruled rule
      → (Sql.piecesFrom (() => rest (Ok (Ok answer))) inside).Keeps rule (left _ => rule left))
    (refused: ∀ (refusal: r) (inside: Sql.Pieces.World db) => rule inside.world.now
      → (Sql.piecesFrom (() => rest (Ok (Err refusal))) inside).Keeps rule (left _ => rule left))
    (failed: ∀ (why: Text) (inside: Sql.Pieces.World db) => rule inside.world.now
      → (Sql.piecesFrom (() => rest (Err why)) inside).Keeps rule (left _ => rule left)):
    Sql.keeps rule start way (() => rest (Sql.outcome first ())) :=
  Sql.Stepping.goesOn rule
    (Sql.Stepping.handed rule gives)
    (left _ => rule left)
    (Sql.outcome first)
    rest
    (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
    (inside came ended =>
      match inside, came with
        | { world = { now, kept = [], way }, used }, Ok (Ok answer) =>
          goesOn answer { world = { now, kept = [], way }, used } ended.right (
            ended.left,
            (state none => Void.impossible none)
          )
        | { world = { now, kept = [], way }, used }, Ok (Err refusal) =>
          refused refusal { world = { now, kept = [], way }, used } ended
        | { world = { now, kept = [], way }, used }, Err why =>
          failed why { world = { now, kept = [], way }, used } ended)
    { world = { now = start, kept = [], way }, used = False }
    kept

--| What comes of a handler whose first part came to `came`.
def Sql.Stepping.stepsOn (next: b → {Sql db, Fail, Throw r} a) (came: Result (Result b r) Text):
    {Sql db} Result (Result a r) Text :=
  match came with
    | Ok (Ok answer) => Sql.outcome (() => next answer) ()
    | Ok (Err refusal) => Ok (Err refusal)
    | Err why => Err why

--| [`Sql.Stepping.stepsOn`] after the first part.
def Sql.Stepping.stepsAfter (next: b → {Sql db, Fail, Throw r} a) (first: () → {Sql db} Result (Result b r) Text) ():
    {Sql db} Result (Result a r) Text :=
  Sql.Stepping.stepsOn next (first ())

--| For the proof of [`Sql.keepsThenSteps`]: what comes of the handler is what
--| comes of its first part, and then of the rest. Induction on the first part.
theorem Sql.Stepping.stepsSplit ∀ (first: () → {Throw r, Fail, Sql db} b) (next: b → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.outcome (() => next (first ())) () = Sql.Stepping.stepsAfter next (Sql.outcome first) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.stepsSplit (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.stepsSplit (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.stepsSplit (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.stepsSplit (() => k y) next (later y)))

--| A handler that decides in a transaction and then goes on, calling nobody:
--| [`Sql.keepsThenCalling`], which has more to say, for one that calls no other
--| service. `kept` is about the transaction, from the state it began in, and
--| `after` about the rest, for whatever answer `gives` is true of.
--|
--|   import Std (Clock, Fail, Instant, List, Nat, Result, Sql, Text, Throw)
--|
--|   @[sql]
--|   type Place = { id: Nat, guest: Text }
--|
--|   @[sql]
--|   type Letter = { id: Nat, place: Nat }
--|
--|   type Course = { places: List Place, letters: List Letter }
--|
--|   def Places.table: Sql.Table Course Place := Sql.table .places (key := .id) |> .withMade .id
--|   def Letters.table: Sql.Table Course Letter := Sql.table .letters (key := .id) |> .withMade .id
--|
--|   def taken: Sql.One Course Nat := Places.table.all.total Sql.count
--|
--|   def holding (guest: Text): Sql.Add Course := Places.table.add (id => { id, guest })
--|
--|   def writing (place: Nat): Sql.Add Course := Letters.table.add (id => { id, place })
--|
--|   --| Holds one of eight places, if one is free.
--|   def held (guest: Text): {Sql Course, Fail, Throw Text} Nat := Sql.transaction (() =>
--|     if taken.fetch ≥ 8 then Throw.throw "full"
--|     match (holding guest).save with
--|       | Ok id => id
--|       | Err _ => Throw.throw "not held")
--|
--|   --| Has a letter sent about it. The place is held even if this fails.
--|   def told (place: Nat): {Sql Course, Fail, Throw Text} Nat := match (writing place).save with
--|     | Ok _ => place
--|     | Err _ => Throw.throw "no letter"
--|
--|   @[allow "split-transaction"] -- the second write takes no place
--|   def booked (guest: Text): {Sql Course, Fail, Throw Text} Nat := told (held guest)
--|
--|   def Course.Fits (course: Course): Prop := course.places.length ≤ 8
--|
--|   theorem heldGives ∀ (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
--|       Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => held guest)) :=
--|     let (closed, same) := Sql.Closed.aroundIs
--|     rewrite same then
--|       match free: taken.value course ≥ 8 with
--|         | True => before
--|         | False =>
--|           match ran: (holding guest).onModel way.asked course with
--|             | Err _ => before
--|             | Ok (id, after) =>
--|               let saved := Sql.Add.onModelSaved _ _ course after id ran
--|               (rewrite (holding guest).savedIs course id after saved then arithmetic, ())
--|
--|   theorem toldSteps ∀ (place: Nat): Sql.Steps Course.Fits (() => told place) :=
--|     let keeps: (writing place).Keeps Course.Fits := course after id before done =>
--|       rewrite (writing place).savedIs course id after done then before
--|     now way kept => keeps.step kept (saved := _ => byComputing) (refused := _ => .impossible)
--|
--|   theorem bookedKeeps ∀ (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
--|       Sql.keeps Course.Fits course way (Sql.outcome (() => booked guest)) :=
--|     Sql.keepsThenSteps [next := told] (heldGives course way guest before) (place _ => toldSteps place)
theorem Sql.keepsThenSteps ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way]
    [first: () → {Throw r, Fail, Sql db} b]
    [next: b → {Sql db, Fail, Throw r} a] (kept: Sql.keepsGiving rule gives start way (Sql.outcome first))
    (after: ∀ (answer: b) => gives answer → Sql.Steps rule (() => next answer)):
    Sql.keeps rule start way (Sql.outcome (() => next (first ()))) :=
  let split: Sql.keeps rule start way (() => Sql.Stepping.stepsAfter next (Sql.outcome first) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.stepsOn next)
      kept
      (answer inside given ruled =>
        Sql.Stepping.keepsFrom rule
          (Sql.outcome (() => next answer))
          (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
          inside
          ruled
          (Sql.Steps.handled False rule
            (() => next answer)
            (Effect.Always.tree (x => Unit) (next answer) (Effect.alwaysUnit (next answer)))
            (after answer given)))
      (_ _ ruled => ruled)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.stepsSplit first next (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() => Sql.outcome (() => next (first ())) ()) := rewrite same then split
  whole

--| What comes of a handler that reads the clock and whose first part came to
--| `came`.
def Sql.Stepping.timedOn (now: Instant) (next: b → {Clock, Sql db, Fail, Throw r} a) (came: Result (Result b r) Text):
    {Sql db} Result (Result a r) Text :=
  match came with
    | Ok (Ok answer) => Sql.outcomeAt now (() => next answer) ()
    | Ok (Err refusal) => Ok (Err refusal)
    | Err why => Err why

--| [`Sql.Stepping.timedOn`] after the first part.
def Sql.Stepping.timedAfter (now: Instant) (next: b → {Clock, Sql db, Fail, Throw r} a)
    (first: () → {Sql db} Result (Result b r) Text) ():
    {Sql db} Result (Result a r) Text :=
  Sql.Stepping.timedOn now next (first ())

--| [`Sql.Stepping.stepsSplit`] for a handler that reads the clock.
theorem Sql.Stepping.timedSplit ∀ (now: Instant)
    (first: () → {Throw r, Fail, Sql db} b) (next: b → {Clock, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.outcomeAt now (() => next (first ())) () = Sql.Stepping.timedAfter now next (Sql.outcome first) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.timedSplit now (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.timedSplit now (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.timedSplit now (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.timedSplit now (() => k y) next (later y)))

--| [`Sql.keepsThenSteps`] for a handler that reads the clock, about
--| [`Sql.outcomeAt`]. Where it asks the time first and gives it to the
--| transaction, as one does that writes down when a place was held, `kept` is the
--| proof of the transaction at the time `now`. With the program of
--| [`Sql.keepsThenSteps`]:
--|
--|   --| Takes no more guests once the course has begun.
--|   def heldBefore (begins: Instant) (guest: Text) (now: Instant): {Sql Course, Fail, Throw Text} Nat :=
--|     if now ≥ begins then Throw.throw "begun" else held guest
--|
--|   @[allow "split-transaction"] -- the second write takes no place
--|   def bookedBefore (begins: Instant) (guest: Text): {Clock, Sql Course, Fail, Throw Text} Nat :=
--|     let now := Clock.now ()
--|     told (heldBefore begins guest now)
--|
--|   theorem heldBeforeGives ∀ (begins now: Instant) (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
--|       Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => heldBefore begins guest now)) :=
--|     match now ≥ begins with
--|       | True => before
--|       | False => heldGives course way guest before
--|
--|   theorem bookedBeforeKeeps ∀ (begins now: Instant) (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
--|       Sql.keeps Course.Fits course way (Sql.outcomeAt now (() => bookedBefore begins guest)) :=
--|     Sql.keepsThenStepsAt
--|       [next := place => told place]
--|       (heldBeforeGives begins now course way guest before)
--|       (place _ => Sql.Steps.withClock (toldSteps place))
--|
--| `next` may read the clock too, so what is proved of it is a
--| [`Sql.StepsWithClock`]; [`Sql.Steps.withClock`] makes one of a [`Sql.Steps`].
--| A handler that asks the time and ends with its transaction has nothing to
--| join: it is [`Sql.keepsWithClock`] of the transaction's own proof.
theorem Sql.keepsThenStepsAt ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [first: () → {Throw r, Fail, Sql db} b]
    [next: b → {Clock, Sql db, Fail, Throw r} a] (kept: Sql.keepsGiving rule gives start way (Sql.outcome first))
    (after: ∀ (answer: b) => gives answer → Sql.StepsWithClock rule (() => next answer)):
    Sql.keeps rule start way (Sql.outcomeAt now (() => next (first ()))) :=
  let split: Sql.keeps rule start way (() => Sql.Stepping.timedAfter now next (Sql.outcome first) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.timedOn now next)
      kept
      (answer inside given ruled =>
        let rest := () => next answer
        Sql.Stepping.keepsFrom rule _
          (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
          inside
          ruled
          (Sql.StepsWithClock.handled False rule now 0 rest
            (Effect.Always.tree (x => Unit) (rest ()) (Effect.alwaysUnit (rest ())))
            (after answer given)))
      (_ _ ruled => ruled)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.timedSplit now first next (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() => Sql.outcomeAt now (() => next (first ())) ()) := rewrite same then split
  whole
