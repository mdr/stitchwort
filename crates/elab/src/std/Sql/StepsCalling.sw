-- Programs that call another service between their writes, for `Sql.keeps`:
-- whatever each call is answered, or fails with, the rule is kept. A file of
-- its own, so that only the proofs that use it load it.
--
-- `call` and `keeps` are there twice, since a law about a program with a given row of
-- abilities doesn't fit one with fewer: `Sql.StepsCalling` for a request's
-- handler, which may refuse, and `Sql.WorkerSteps` for a worker, which has
-- nobody to refuse. docs/proposals/laws-across-abilities.md says why.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)

--| [`Http.Client.givenFrom`] in the row of a request's handler.
def Sql.Stepping.answered (answers: Http.Client.Answers) (made: Nat)
    (prog: () → {Http.Client, Clock, Sql db, Fail, Throw r} a) ():
    {Clock, Sql db, Fail, Throw r} a :=
  Http.Client.givenFrom answers made prog

--| Each write and add of `prog` keeps `rule`, from any state that keeps it,
--| whatever the other services it calls answer, or fail to:
--| [`Sql.StepsWithClock`] for a handler that uses [`Http.Client`]. The calls may
--| be answered differently each time, and others may write between them, if what
--| they write keeps the rule.
--|
--|     import Std (Clock, Fail, Http, List, Nat, Result, Sql, Text, Throw)
--|     import Std.Http (Client, Hole, Origin, Path)
--|     import Std.Http.Method (Get)
--|
--|     @[sql]
--|     type Job = { id: Nat, advice: Text }
--|
--|     type Shop = { jobs: List Job }
--|
--|     def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
--|
--|     def Expert.advice: Path Nat := Path.from "advice" |> .hole (Hole.nat "job")
--|
--|     --| What is done with the answer: a function of its own, for the proof.
--|     def noted (id: Nat) (answer: Result Text Http.Problem): {Sql Shop, Throw Text, Fail} Text := match answer with
--|       | Err problem => Throw.throw problem.describe
--|       | Ok advice =>
--|         match (Jobs.table.insert { id, advice }).save with
--|           | Ok _ => advice
--|           | Err _ => Throw.throw "that job has its advice"
--|
--|     --| Asks another service, then saves what it said.
--|     @[allow "unused-ability"] -- the clock is there for `advisedSteps`, which needs this row
--|     def advised (expert: Origin) (id: Nat): {Client, Clock, Sql Shop, Fail, Throw Text} Text :=
--|       noted id (Client.call Get expert Expert.advice id Text)
--|
--|     --| Any rule that a new job keeps is kept.
--|     theorem advisedSteps ∀ (rule: Shop → Prop) (expert: Origin) (id: Nat)
--|         (added: ∀ (shop after: Shop) (advice: Text) (before: rule shop)
--|             (done: (Jobs.table.insert { id, advice }).apply shop = Ok after) =>
--|           rule after):
--|         Sql.StepsCalling rule (() => advised expert id) :=
--|       Sql.StepsCalling.call [call := () => Client.call Get expert Expert.advice id Text] [next := noted id] (match
--|         | Err _ => _ _ _ => byComputing
--|         | Ok advice => _ _ now kept =>
--|           match saved: (Jobs.table.insert { id, advice }).apply now with
--|             | Ok after => (added now after advice kept saved, byComputing)
--|             | Err _ => _ => byComputing)
--|
--| `(advisedSteps …).keeps before` is then [`Sql.keeps`]. Where nothing is
--| called, `_ _ now kept => …` goes on as for [`Sql.Steps`]: the first two are
--| the answers and how many calls were made. A `_ => byComputing` is a program
--| that has refused or failed. The program's row has to be this one, `Clock`
--| and `Throw` included, or [`Sql.WorkerSteps`]'s: with fewer, the laws don't
--| fit it.
def Sql.StepsCalling (rule: db → Prop) (prog: () → {Http.Client, Clock, Sql db, Fail, Throw r} a): Prop :=
  ∀ (answers: Http.Client.Answers) (made: Nat) => Sql.StepsWithClock rule (Sql.Stepping.answered answers made prog)

--| For the proof of [`Sql.StepsCalling.call`]. Proof idea: induction on the
--| calls. Each is answered by `answers`, which leaves the same part with one call
--| fewer, and `after` speaks of any number of calls made.
theorem Sql.StepsCalling.callFrom ∀ (rule: db → Prop)
    (call: () → {Http.Client} b) (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (call ()))
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (() => next (call ())) :=
  answers made =>
    match reify call with
      | return x => after x answers made
      | Http.Client.send asked, k =>
        match tree with
          | AlwaysCall later =>
            Sql.StepsCalling.callFrom rule (() => k (answers made asked)) next (later _) after answers (made + 1)

--| At a part that calls another service, and does nothing else: whatever it
--| comes to, the rest keeps the rule. The part may make many calls, or none; a
--| [`Http.Client.call`] is one, and so is a function round it. Name the part,
--| `[call := () => ask api order]`: it isn't found by itself. If more is done in
--| the rest than one `match` on the answer, name `next` too.
theorem Sql.StepsCalling.call ∀ [rule: db → Prop]
    [call: () → {Http.Client} b] [next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (() => next (call ())) :=
  Sql.StepsCalling.callFrom rule call next
    (Effect.Always.tree (x => Unit) (call ()) (Effect.alwaysUnit (call ())))
    after

--| `first`, which calls nobody, and then the rest with its calls answered.
def Sql.Stepping.thenAnswered (answers: Http.Client.Answers) (made: Nat) (first: () → {Clock, Sql db, Fail, Throw r} b)
    (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a) ():
    {Clock, Sql db, Fail, Throw r} a :=
  let x := first ()
  Sql.Stepping.answered answers made (() => next x) ()

--| Answering the calls of a program does nothing to a first part without any.
theorem Sql.Stepping.answeredFirst ∀ (answers: Http.Client.Answers) (made: Nat)
    (first: () → {Clock, Sql db, Fail, Throw r} b) (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a):
    Sql.Stepping.answered answers made (() => next (first ())) ()
      = Sql.Stepping.thenAnswered answers made first next () :=
  Effect.passesFirst (Sql.Stepping.answered answers made) cases

--| At a part that calls nobody and has a proof of its own, such as a loop of
--| writes: the rest is to keep the rule whatever the part came to.
theorem Sql.StepsCalling.bind ∀ [rule: db → Prop]
    [first: () → {Clock, Sql db, Fail, Throw r} b] [next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsWithClock rule first)
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (() => next (first ())) :=
  answers made =>
    rewrite Sql.Stepping.answeredFirst answers made first next then
      Sql.StepsWithClock.bind
        [prog := first]
        [next := x => Sql.Stepping.answered answers made (() => next x) ()]
        steps
        (x => after x answers made)

--| Answering the calls of a program does nothing to one without any.
theorem Sql.Stepping.answeredNone ∀ (answers: Http.Client.Answers)
    (made: Nat) (prog: () → {Clock, Sql db, Fail, Throw r} a):
    Sql.Stepping.answered answers made (() => prog ()) () = prog () :=
  Effect.passes (Sql.Stepping.answered answers made) cases

--| The rest of a program, where it makes no more calls and has a proof of its
--| own.
theorem Sql.StepsCalling.noCalls ∀ [rule: db → Prop] [prog: () → {Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsWithClock rule prog):
    Sql.StepsCalling rule (() => prog ()) :=
  answers made => rewrite Sql.Stepping.answeredNone answers made prog then steps

--| Whatever the other services answer, or fail to, the rule is kept, beside
--| other requests that keep it.
theorem Sql.StepsCalling.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [service: () → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsCalling rule service) (before: rule start):
    Sql.keeps rule start way (Sql.outcomeAt now (() => Http.Client.given answers service)) :=
  Sql.StepsWithClock.keeps (steps answers 0) before

--| [`Http.Client.givenFrom`] in the row of a worker.
def Sql.Stepping.worked (answers: Http.Client.Answers) (made: Nat) (work: () → {Http.Client, Clock, Sql db, Fail} a) ():
    {Clock, Sql db, Fail} a :=
  Http.Client.givenFrom answers made work

--| [`Sql.outcomeAt`] for a worker that calls other services: at the time `now`,
--| its calls answered by `answers`, and its failure a value. It has nobody to
--| refuse, so the inner `Result` is always `Ok`.
def Sql.workerOutcome (now: Instant) (answers: Http.Client.Answers) (work: () → {Http.Client, Clock, Sql db, Fail} a):
    () → {Sql db} Result (Result a Empty) Text :=
  Sql.outcomeAt now (() => Sql.Stepping.worked answers 0 work ())

--| [`Sql.StepsCalling`] for a worker: a program outside any request, which calls
--| another service and writes down what it answered, and can't refuse. Each of
--| its writes keeps `rule`, from any state that keeps it, whatever the calls
--| come to. The guide's chapter 16 proves one that takes payments.
def Sql.WorkerSteps (rule: db → Prop) (prog: () → {Http.Client, Clock, Sql db, Fail} a): Prop :=
  ∀ (answers: Http.Client.Answers) (made: Nat) => Sql.StepsWithClock [r := Empty] rule (() =>
    Sql.Stepping.worked answers made prog ())

--| For the proof of [`Sql.WorkerSteps.call`]. Proof idea: induction on the
--| calls. Each is answered by `answers`, which leaves the same part with one call
--| fewer, and `after` speaks of any number of calls made.
theorem Sql.WorkerSteps.callFrom ∀ (rule: db → Prop)
    (call: () → {Http.Client} b) (next: b → {Http.Client, Clock, Sql db, Fail} a)
    (tree: Effect.AlwaysTree (x => Unit) (call ()))
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.WorkerSteps rule (() => next (call ())) :=
  answers made =>
    match reify call with
      | return x => after x answers made
      | Http.Client.send asked, k =>
        match tree with
          | AlwaysCall later =>
            Sql.WorkerSteps.callFrom rule (() => k (answers made asked)) next (later _) after answers (made + 1)

--| [`Sql.StepsCalling.call`] for a worker: at a part that calls another service,
--| and does nothing else, the rest keeps the rule whatever it comes to.
theorem Sql.WorkerSteps.call ∀ [rule: db → Prop]
    [call: () → {Http.Client} b] [next: b → {Http.Client, Clock, Sql db, Fail} a]
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.WorkerSteps rule (() => next (call ())) :=
  Sql.WorkerSteps.callFrom rule call next (Effect.Always.tree (x => Unit) (call ()) (Effect.alwaysUnit (call ()))) after

--| Whatever the other services answer, or fail to, a worker keeps the rule,
--| beside others that keep it.
theorem Sql.WorkerSteps.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [work: () → {Http.Client, Clock, Sql db, Fail} a]
    (steps: Sql.WorkerSteps rule work) (before: rule start):
    Sql.keeps rule start way (Sql.workerOutcome now answers work) :=
  Sql.StepsWithClock.keeps (steps answers 0) before
