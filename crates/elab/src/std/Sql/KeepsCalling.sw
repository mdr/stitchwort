-- Handlers that call another service and are proved in two parts, what is
-- decided in a transaction before the call and what is done after it; and the
-- laws that carry a proof of `Sql.keeps` into a service that calls. A file of its
-- own, so that only the proofs that use it load it. See KeepsThen.sw.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Effect.Comp (Call, Done)

--| What comes of a handler that calls other services and whose first part came to
--| `came`.
def Sql.Stepping.callingOn (now: Instant) (answers: Http.Client.Answers)
    (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a) (came: Result (Result b r) Text):
    {Sql db} Result (Result a r) Text :=
  match came with
    | Ok (Ok answer) => Sql.outcomeCalling now answers (() => next answer) ()
    | Ok (Err refusal) => Ok (Err refusal)
    | Err why => Err why

--| [`Sql.Stepping.callingOn`] after the first part.
def Sql.Stepping.callingAfter (now: Instant) (answers: Http.Client.Answers)
    (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a) (first: () → {Sql db} Result (Result b r) Text) ():
    {Sql db} Result (Result a r) Text :=
  Sql.Stepping.callingOn now answers next (first ())

--| For the proof of [`Sql.keepsThenCalling`]: what comes of the handler is what
--| comes of its first part, and then of the rest. Induction on the first part.
theorem Sql.Stepping.callingSplit ∀ (now: Instant) (answers: Http.Client.Answers)
    (first: () → {Throw r, Fail, Sql db} b) (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.outcomeCalling now answers (() => next (first ())) ()
      = Sql.Stepping.callingAfter now answers next (Sql.outcome first) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.callingSplit now answers (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.callingSplit now answers (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.callingSplit now answers (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.callingSplit now answers (() => k y) next (later y)))

--| A program whose steps keep the rule, whatever its calls are answered, from the
--| middle of a piece.
theorem Sql.Stepping.callingFrom ∀ [rule: db → Prop] [now: Instant]
    [answers: Http.Client.Answers] [rest: () → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsCalling rule rest)
    (inside: Sql.Pieces.World db) (ruled: inside.world.Ruled rule):
    (Sql.piecesFrom (Sql.outcomeCalling now answers rest) inside).Keeps rule (left _ => rule left) :=
  let service := Sql.Stepping.answered answers 0 rest
  Sql.Stepping.keepsFrom rule _
    (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
    inside
    ruled
    (Sql.StepsWithClock.handled False rule now 0 service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      (steps answers 0))

--| **A handler that decides in a transaction, calls another service, and then
--| writes** keeps the rule: `next (first ())`, where `first` is the transaction
--| and `next` all that comes after it. Every service that sells the last of
--| something and is paid through somebody else's API has this shape.
--|
--| The two parts are proved apart, each in the way that fits it. `kept` follows
--| the transaction as a whole, from the state it began in ([`Sql.keepsGiving`]),
--| so its write may keep the rule only because of what was counted before it.
--| `after` follows the rest step by step ([`Sql.StepsCalling`]), whatever the
--| calls are answered and whatever others write meanwhile: each write there has
--| to keep the rule from any state. Of the transaction `after` knows what `gives`
--| says of its answer, and no more.
--|
--|     import Std (Clock, Empty, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw)
--|     import Std.Http (Client, Hole, Origin, Path, Problem)
--|     import Std.Http.Method (Get)
--|
--|     @[sql]
--|     type Place = { id: Nat, pay: Option Text }
--|
--|     type Course = { places: List Place }
--|
--|     def Places.table: Sql.Table Course Place := Sql.table .places (key := .id) |> .withMade .id
--|
--|     def taken: Sql.One Course Nat := Places.table.all.total Sql.count
--|
--|     def holding: Sql.Add Course := Places.table.add (id => { id, pay = None })
--|
--|     def paidAt (id: Nat) (pay: Text): Sql.Write Course := Places.table.set [Sql.to .pay (Some pay)] .id (Sql.is id)
--|
--|     --| Holds one of eight places, if one is free.
--|     def held: {Sql Course, Fail, Throw Text} Nat := Sql.transaction (() =>
--|       if taken.fetch ≥ 8 then Throw.throw "full"
--|       match holding.save with
--|         | Ok id => id
--|         | Err _ => Throw.throw "not held")
--|
--|     def linked (id: Nat) (answer: Result Text Problem): {Sql Course, Fail, Throw Text} Text :=
--|       match answer with
--|         | Err problem => Throw.throw problem.describe
--|         | Ok pay =>
--|           match (paidAt id pay).save with
--|             | Ok _ => pay
--|             | Err _ => Throw.throw "not saved"
--|
--|     --| Asks where the place is paid for, and writes it down.
--|     def asked (api: Origin) (id: Nat): {Client, Sql Course, Fail, Throw Text} Text :=
--|       linked id (Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text)
--|
--|     @[allow "split-transaction"] -- the second write takes no place
--|     def booked (api: Origin): {Client, Sql Course, Fail, Throw Text} Text := asked api held
--|
--|     --| No more than eight places are held.
--|     def Course.Fits (course: Course): Prop := course.places.length ≤ 8
--|
--|     theorem heldGives ∀ (course: Course) (way: Sql.Way) (before: course.Fits):
--|         Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => held)) :=
--|       let (closed, same) := Sql.Closed.aroundIs
--|       rewrite same then
--|         match free: taken.value course ≥ 8 with
--|           | True => before
--|           | False =>
--|             match ran: holding.onModel way.asked course with
--|               | Err _ => before
--|               | Ok (id, after) =>
--|                 let saved := Sql.Add.onModelSaved _ _ course after id ran
--|                 (rewrite holding.savedIs course id after saved then arithmetic, ())
--|
--|     theorem paidAtFits ∀ (id: Nat) (pay: Text): (paidAt id pay).Keeps Course.Fits := course after before done =>
--|       rewrite (paidAt id pay).savedIs course after done then arithmetic [List.lengthMap course.places _]
--|
--|     theorem askedSteps ∀ (api: Origin) (id: Nat): Sql.StepsCalling Course.Fits (() => asked api id) :=
--|       Sql.StepsCalling.callThenSql
--|         [call := () => Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text]
--|         [next := linked id]
--|         (match
--|           | Err _ => .impossible
--|           | Ok pay => now kept =>
--|             (paidAtFits id pay).step kept (saved := byComputing) (refused := _ => .impossible))
--|
--|     theorem bookedKeeps ∀ (api: Origin) (course: Course) (way: Sql.Way)
--|         (now: Instant) (answers: Client.Answers) (before: course.Fits):
--|         Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => booked api)) :=
--|       Sql.keepsThenCallingNoClock [next := asked api] (heldGives course way before) (id _ => askedSteps api id)
--|
--| **How the handler has to be written.** The transaction and what follows it are
--| functions of their own, joined as `next (first ())`; name `next` in the call.
--| `first` performs `{Sql db, Fail, Throw r}`, as a transaction does, and `next`
--| has the row of [`Sql.StepsCalling`], or less. A handler that names no `Clock`
--| in its own type, as this one, has [`Sql.keepsThenCallingNoClock`], and one of a
--| row `{Http.Client, Clock, Sql db, Fail, Throw r}` this law. For a worker there
--| is [`Sql.keepsThenWorking`], and for a handler that calls nobody
--| [`Sql.keepsThenSteps`]. If every write keeps the rule from any state, the
--| transaction's too, all of the handler is a [`Sql.StepsCalling.bind`].
--|
--| **A handler that asks the time first** and gives it to the transaction, as one
--| does that writes down when a place was held, has this law too. `kept` is then
--| the proof of the transaction at the time `now`:
--|
--|     --| Takes no more guests once the course has begun.
--|     def heldBefore (begins now: Instant): {Sql Course, Fail, Throw Text} Nat :=
--|       if now ≥ begins then Throw.throw "begun" else held
--|
--|     @[allow "split-transaction"] -- the second write takes no place
--|     def bookedBefore (begins: Instant) (api: Origin): {Client, Clock, Sql Course, Fail, Throw Text} Text :=
--|       let now := Clock.now ()
--|       asked api (heldBefore begins now)
--|
--|     theorem heldBeforeGives ∀ (begins now: Instant) (course: Course) (way: Sql.Way) (before: course.Fits):
--|         Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => heldBefore begins now)) :=
--|       match now ≥ begins with
--|         | True => before
--|         | False => heldGives course way before
--|
--|     theorem bookedBeforeKeeps ∀ (begins: Instant) (api: Origin) (course: Course) (way: Sql.Way)
--|         (now: Instant) (answers: Client.Answers) (before: course.Fits):
--|         Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => bookedBefore begins api)) :=
--|       Sql.keepsThenCalling
--|         [next := id => asked api id]
--|         (heldBeforeGives begins now course way before)
--|         (id _ => askedSteps api id)
--|
--| One that **ends with its transaction** has no `next`, and calls nobody:
--| [`Sql.keepsWithCalls`] carries its proof, or [`Sql.keepsAtWithCalls`] if it
--| asks the time itself.
--|
--| Proof idea: what comes of the handler is what comes of its first part, and then
--| of the rest. The rest goes on in the middle of the transaction's piece, from the
--| state that the transaction left, which keeps the rule.
theorem Sql.keepsThenCalling ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [first: () → {Throw r, Fail, Sql db} b]
    [next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (kept: Sql.keepsGiving rule gives start way (Sql.outcome first))
    (after: ∀ (answer: b) => gives answer → Sql.StepsCalling rule (() => next answer)):
    Sql.keeps rule start way (Sql.outcomeCalling now answers (() => next (first ()))) :=
  let split: Sql.keeps rule start way (() => Sql.Stepping.callingAfter now answers next (Sql.outcome first) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.callingOn now answers next)
      kept
      (answer inside given ruled => Sql.Stepping.callingFrom (after answer given) inside ruled)
      (_ _ ruled => ruled)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.callingSplit now answers first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() => Sql.outcomeCalling now answers (() => next (first ())) ()) :=
    rewrite same then split
  whole

--| [`Sql.Stepping.callingSplit`] for a handler that reads no clock.
theorem Sql.Stepping.unclockedSplit ∀ (now: Instant) (answers: Http.Client.Answers)
    (first: () → {Throw r, Fail, Sql db} b) (next: b → {Http.Client, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.outcomeCallingNoClock now answers (() => next (first ())) ()
      = Sql.Stepping.callingAfter now answers (x => next x) (Sql.outcome first) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedSplit now answers (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedSplit now answers (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedSplit now answers (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedSplit now answers (() => k y) next (later y)))

--| [`Sql.keepsThenCalling`] for a handler whose type names no `Clock`,
--| `{Http.Client, Sql db, Fail, Throw r}`. `next` has the same row, or less.
theorem Sql.keepsThenCallingNoClock ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [first: () → {Throw r, Fail, Sql db} b]
    [next: b → {Http.Client, Sql db, Fail, Throw r} a] (kept: Sql.keepsGiving rule gives start way (Sql.outcome first))
    (after: ∀ (answer: b) => gives answer → Sql.StepsCalling rule (() => next answer)):
    Sql.keeps rule start way (Sql.outcomeCallingNoClock now answers (() => next (first ()))) :=
  let split: Sql.keeps rule start way (() =>
    Sql.Stepping.callingAfter now answers (x => next x) (Sql.outcome first) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.callingOn now answers (x => next x))
      kept
      (answer inside given ruled => Sql.Stepping.callingFrom (after answer given) inside ruled)
      (_ _ ruled => ruled)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.unclockedSplit now answers first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() => Sql.outcomeCallingNoClock now answers (() => next (first ())) ()) :=
    rewrite same then split
  whole

--| What comes of a worker whose first part came to `came`.
def Sql.Stepping.workingOn (now: Instant) (answers: Http.Client.Answers)
    (next: b → {Http.Client, Clock, Sql db, Fail} a) (came: Result (Result b Empty) Text):
    {Sql db} Result (Result a Empty) Text :=
  match came with
    | Ok (Ok answer) => Sql.workerOutcome now answers (() => next answer) ()
    | Ok (Err none) => Empty.absurd none
    | Err why => Err why

--| [`Sql.Stepping.workingOn`] after the first part.
def Sql.Stepping.workingAfter (now: Instant) (answers: Http.Client.Answers)
    (next: b → {Http.Client, Clock, Sql db, Fail} a) (first: () → {Sql db} Result (Result b Empty) Text) ():
    {Sql db} Result (Result a Empty) Text :=
  Sql.Stepping.workingOn now answers next (first ())

--| [`Sql.Stepping.callingSplit`] for a worker.
theorem Sql.Stepping.workingSplit ∀ (now: Instant) (answers: Http.Client.Answers)
    (first: () → {Fail, Sql db} b) (next: b → {Http.Client, Clock, Sql db, Fail} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.workerOutcome now answers (() => next (first ())) ()
      = Sql.Stepping.workingAfter now answers next (Sql.outcome (() => first ())) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.workingSplit now answers (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.workingSplit now answers (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.workingSplit now answers (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.workingSplit now answers (() => k y) next (later y)))

--| [`Sql.keepsThenCalling`] for a worker, which has nobody to refuse: a
--| transaction that decides, such as one that claims a job, then calls, then
--| writes. It may ask the time first, as a handler may. The transaction is a
--| function that is `{Sql db, Fail}`, a [`Throw.never`] round a
--| [`Sql.transaction`], and its proof is about
--| `Sql.outcome [r := Empty] (() => claimed ())`.
--|
--| It is about one such job from the state it began in. For a round that does this
--| for each of a list, let the round call the job for one item after another, and
--| prove the job: [`Sql.everyMixtureKeeps`] is then about any number of them, in
--| any order. A loop's laws, such as [`Sql.WorkerSteps.filterMap`], don't fit, as
--| they ask that each write keep the rule from any state.
--|
--|     --| Holds a place for the next guest who waits, if one is free.
--|     def offered: {Sql Course, Fail} Option Nat := Throw.never (() =>
--|       Sql.transaction (() => if taken.fetch ≥ 8 then None else holding.save |> match some | Ok id => id))
--|
--|     --| Asks for a payment, for whoever looks at the API's own list.
--|     def noticed (api: Origin): (place: Option Nat) → {Client, Sql Course, Fail} ()
--|       | None => ()
--|       | Some id =>
--|         let _ := Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text
--|         ()
--|
--|     theorem offeredKeeps ∀ (api: Origin) (course: Course) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
--|         (before: course.Fits):
--|         Sql.keeps Course.Fits course way (Sql.workerOutcome now answers (() => noticed api offered)) :=
--|       let claim: Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome [r := Empty] (() => offered)) :=
--|         let (closed, same) := Sql.Closed.aroundIs
--|         rewrite same then
--|           match free: taken.value course ≥ 8 with
--|             | True => (before, ())
--|             | False =>
--|               match ran: holding.onModel way.asked course with
--|                 | Err _ => (before, ())
--|                 | Ok (id, after) =>
--|                   let saved := Sql.Add.onModelSaved _ _ course after id ran
--|                   (rewrite holding.savedIs course id after saved then arithmetic, ())
--|       Sql.keepsThenWorking [next := noticed api] claim (place _ =>
--|         match place with
--|           | None => _ _ => byComputing
--|           | Some id => Sql.WorkerSteps.callThenSql
--|             [call := () => Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text]
--|             [next := _ => ()]
--|             (_ => byComputing))
theorem Sql.keepsThenWorking ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [first: () → {Fail, Sql db} b] [next: b → {Http.Client, Clock, Sql db, Fail} a]
    (kept: Sql.keepsGiving rule gives start way (Sql.outcome [r := Empty] (() => first ())))
    (after: ∀ (answer: b) => gives answer → Sql.WorkerSteps rule (() => next answer)):
    Sql.keeps rule start way (Sql.workerOutcome now answers (() => next (first ()))) :=
  let split: Sql.keeps rule start way (() =>
    Sql.Stepping.workingAfter now answers next (Sql.outcome (() => first ())) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.workingOn now answers next)
      kept
      (answer inside given ruled =>
        let work := () => Sql.Stepping.worked answers 0 (() => next answer) ()
        Sql.Stepping.keepsFrom rule _
          (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
          inside
          ruled
          (Sql.StepsWithClock.handled
            [r := Empty]
            False
            rule
            now
            0
            work
            (Effect.Always.tree (x => Unit) (work ()) (Effect.alwaysUnit (work ())))
            (after answer given answers 0)))
      (none _ _ => Empty.impossible none)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.workingSplit now answers first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() => Sql.workerOutcome now answers (() => next (first ())) ()) :=
    rewrite same then split
  whole

--| [`Sql.Stepping.workingSplit`] for a worker that reads no clock.
theorem Sql.Stepping.unclockedWorkSplit ∀ (now: Instant) (answers: Http.Client.Answers)
    (first: () → {Fail, Sql db} b) (next: b → {Http.Client, Sql db, Fail} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ())):
    Sql.workerOutcome now answers (Sql.Stepping.unclockedWork (() => next (first ()))) ()
      = Sql.Stepping.workingAfter now answers (x => next x) (Sql.outcome (() => first ())) () :=
  match reify first with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedWorkSplit now answers (() => k y) next (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedWorkSplit now answers (() => k y) next (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedWorkSplit now answers (() => k y) next (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong
            (Call _)
            (Quot.funext _ _ _ _ (y => Sql.Stepping.unclockedWorkSplit now answers (() => k y) next (later y)))

--| [`Sql.keepsThenWorking`] for a worker whose type names no `Clock`,
--| `{Http.Client, Sql db, Fail}`, as a function of its own. Where the two parts are
--| joined in the statement itself, `() => tell api (claimed ())`, it is
--| [`Sql.keepsThenWorking`] whatever each names.
theorem Sql.keepsThenWorkingNoClock ∀ [rule: db → Prop] [gives: b → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [first: () → {Fail, Sql db} b] [next: b → {Http.Client, Sql db, Fail} a]
    (kept: Sql.keepsGiving rule gives start way (Sql.outcome [r := Empty] (() => first ())))
    (after: ∀ (answer: b) => gives answer → Sql.WorkerSteps rule (() => next answer)):
    Sql.keeps rule start way (Sql.workerOutcome now answers (Sql.Stepping.unclockedWork (() => next (first ())))) :=
  let split: Sql.keeps rule start way (() =>
    Sql.Stepping.workingAfter now answers (x => next x) (Sql.outcome (() => first ())) ()) :=
    Sql.Stepping.givingThen
      (Sql.Stepping.workingOn now answers (x => next x))
      kept
      (answer inside given ruled =>
        let work := () => Sql.Stepping.worked answers 0 (() => next answer) ()
        Sql.Stepping.keepsFrom rule _
          (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
          inside
          ruled
          (Sql.StepsWithClock.handled
            [r := Empty]
            False
            rule
            now
            0
            work
            (Effect.Always.tree (x => Unit) (work ()) (Effect.alwaysUnit (work ())))
            (after answer given answers 0)))
      (none _ _ => Empty.impossible none)
      (_ _ ruled => ruled)
  let same :=
    Sql.Stepping.unclockedWorkSplit now answers first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
  let whole: Sql.keeps rule start way (() =>
    Sql.workerOutcome now answers (Sql.Stepping.unclockedWork (() => next (first ()))) ()) :=
    rewrite same then split
  whole

--| The law to carry a proof that a handler keeps the rule over to a service that
--| also calls another service. The handler itself only uses the database, and the
--| proof still holds in a program that does more than that. It is
--| [`Sql.keepsWithClock`] for a service that calls.
--| `kept` is about [`Sql.outcome`]. For a handler that reads the clock, and so has a
--| proof about [`Sql.outcomeAt`], there is [`Sql.keepsAtWithCalls`], and for one
--| proved step by step [`Sql.StepsCalling.noCallsOrClock`].
--| With the program of [`Sql.keepsThenCalling`]:
--|
--|     def free: {Sql Course, Fail, Throw Text} Nat := 8 - taken.fetch
--|
--|     theorem freeReads: Sql.OnlyReads (() => free) := rule => cases
--|
--|     theorem freeServed ∀ (course: Course) (way: Sql.Way) (now: Instant)
--|         (answers: Client.Answers) (before: course.Fits):
--|         Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => free)) :=
--|       Sql.keepsWithCalls (freeReads.keeps before)
theorem Sql.keepsWithCalls ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant] [answers: Http.Client.Answers]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcomeCalling now answers (() => service ())) :=
  rewrite Sql.Stepping.answeredTimed answers 0 service then Sql.keepsWithClock kept

--| The law to carry a proof about a handler that reads the clock over to a
--| service that also calls another service: it still keeps the rule there.
--| `kept` is about [`Sql.outcomeAt`]; for a handler that doesn't read the clock
--| there is [`Sql.keepsWithCalls`].
--|
--| A handler that asks the time, gives it to a transaction, and **ends with that
--| transaction** goes through two laws. [`Sql.keepsWithClock`] makes the proof of
--| the transaction at the time `now` one of the handler, and this law carries it
--| here. With the program of [`Sql.keepsThenCalling`]:
--|
--|     def heldUntil (begins now: Instant): {Sql Course, Fail, Throw Text} Nat := Sql.transaction (() =>
--|       if now ≥ begins ∨ taken.fetch ≥ 8 then Throw.throw "full, or begun"
--|       match holding.save with
--|         | Ok id => id
--|         | Err _ => Throw.throw "not held")
--|
--|     def reserved (begins: Instant): {Clock, Sql Course, Fail, Throw Text} Nat := heldUntil begins (Clock.now ())
--|
--|     theorem reservedKeeps ∀ (begins: Instant) (course: Course) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
--|         (transaction: Sql.keeps Course.Fits course way (Sql.outcome (() => heldUntil begins now))):
--|         Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => reserved begins)) :=
--|       Sql.keepsAtWithCalls (Sql.keepsWithClock transaction)
--|
--| `transaction` is proved as in [`Sql.keeps`]. [`Sql.keepsWithCalls`] of it isn't
--| enough: the handler's type names a `Clock`, and the transaction's doesn't.
theorem Sql.keepsAtWithCalls ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers]
    [service: () → {Clock, Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcomeAt now service)):
    Sql.keeps rule start way (Sql.outcomeCalling now answers (() => service ())) :=
  rewrite Sql.Stepping.answeredNone answers 0 service then kept

--| The law to carry a proof that a handler keeps the rule over to a service that
--| also calls another service, and of which no handler reads the clock
--| ([`Sql.outcomeCallingNoClock`]). [`Sql.keepsWithCalls`] is for one that may.
theorem Sql.keepsWithCallsNoClock ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcomeCallingNoClock now answers (() => service ())) :=
  let timed: Sql.keeps rule start way
    (Sql.outcomeAt now (() => Sql.Stepping.answeredUnclocked answers 0 (() => service ()) ())) :=
    rewrite Sql.Stepping.answeredUnclockedNone answers 0 service then Sql.keepsWithClock kept
  timed

--| The answer of `prog`, with `f` applied to it.
def Sql.Stepping.mappedTimed (f: a → b) (prog: () → {Clock, Sql db, Fail, Throw r} a) ():
    {Clock, Sql db, Fail, Throw r} b :=
  f (prog ())

--| For the proof of [`Sql.keepsMapAnswerCalling`]. Proof idea: induction on the
--| program. Its calls are answered alike, and its other operations are the same
--| until it answers.
theorem Sql.Stepping.answeredMaps ∀ (answers: Http.Client.Answers) (made: Nat)
    (f: a → b) (service: () → {Http.Client, Clock, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.Stepping.answered answers made (() => f (service ())) ()
      = Sql.Stepping.mappedTimed f (Sql.Stepping.answered answers made service) () :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Throw.raise _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Http.Client.send asked, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.answeredMaps answers (made + 1) f (() => k (answers made asked)) (later _)
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.answeredMaps answers made f (() => k y) (later y)))

--| [`Sql.keepsMapAnswer`] for a handler that calls other services: a route made
--| with [`Http.Route.serving`] writes a response from what its handler gives,
--| which changes nothing in the database.
--| `Route.handles (guest => Sql.keepsMapAnswerCalling (bookedKeeps api guest studio way now answers before))`
--| is the line of such a route. In a service of which no handler reads the clock it
--| is [`Sql.keepsMapAnswerCallingNoClock`].
theorem Sql.keepsMapAnswerCalling ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [service: () → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    [f: a → b] (kept: Sql.keeps rule start way (Sql.outcomeCalling now answers service)):
    Sql.keeps rule start way (Sql.outcomeCalling now answers (() => f (service ()))) :=
  let mapped: Sql.keeps rule start way
    (Sql.outcomeAt now (() => Sql.Stepping.mappedTimed f (Sql.Stepping.answered answers 0 service) ())) :=
    Sql.keepsMapAnswerAt kept
  let same :=
    Sql.Stepping.answeredMaps answers 0 f service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
  let whole: Sql.keeps rule start way
    (Sql.outcomeAt now (() => Sql.Stepping.answered answers 0 (() => f (service ())) ())) :=
    rewrite same then mapped
  whole

--| The answer of `service`, a program that calls and reads no clock, with `f`
--| applied to it, in the row of a program that may read the clock.
def Sql.Stepping.mappedUnclocked (f: a → b) (service: () → {Http.Client, Sql db, Fail, Throw r} a) ():
    {Http.Client, Clock, Sql db, Fail, Throw r} b :=
  f (Sql.Stepping.unclocked service ())

--| [`Sql.keepsMapAnswerCalling`] in a service of which no handler reads the
--| clock: [`Sql.outcomeCallingNoClock`]. `kept` is the handler's theorem, about
--| [`Sql.outcomeCalling`].
theorem Sql.keepsMapAnswerCallingNoClock ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [service: () → {Http.Client, Sql db, Fail, Throw r} a]
    [f: a → b] (kept: Sql.keeps rule start way (Sql.outcomeCallingNoClock now answers service)):
    Sql.keeps rule start way (Sql.outcomeCallingNoClock now answers (() => f (service ()))) :=
  let mapped: Sql.keeps rule start way
    (Sql.outcomeCalling now answers (() => Sql.Stepping.mappedUnclocked f service ())) :=
    Sql.keepsMapAnswerCalling kept
  let same: Sql.Stepping.unclocked (() => f (service ())) () = Sql.Stepping.mappedUnclocked f service () :=
    Effect.translateBind _ (x => Done (f x)) (service ())
  let whole: Sql.keeps rule start way
    (Sql.outcomeCalling now answers (() => Sql.Stepping.unclocked (() => f (service ())) ())) :=
    rewrite same then mapped
  whole
