-- Programs that call another service between their writes, for `Sql.keeps`:
-- whatever each call is answered, or fails with, the rule is kept. A file of
-- its own, so that only the proofs that use it load it.
--
-- Every law is there twice, since a law about a program with a given row of
-- abilities doesn't fit one with fewer: `Sql.StepsCalling` for a request's
-- handler, which may refuse, and `Sql.WorkerSteps` for a worker, which has
-- nobody to refuse. docs/proposals/laws-across-abilities.md says why.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known)
import Sql.Mark (Begin, Unmeant)

--| [`Http.Client.givenFrom`] in the row of a request's handler.
def Sql.Stepping.answered (answers: Http.Client.Answers) (made: Nat)
    (prog: () → {Http.Client, Clock, Sql db, Fail, Throw r} a) ():
    {Clock, Sql db, Fail, Throw r} a :=
  Http.Client.givenFrom answers made prog

--| [`Sql.outcomeAt`] for a handler that calls other services: at the time `now`,
--| its calls answered by `answers`. It is
--| `Sql.outcomeAt now (() => Client.given answers service)`, and a proof of one
--| is a proof of the other where `service` is a handler with all of this row in
--| its type.
--|
--| A service of which no handler reads the clock is gone through with
--| [`Sql.outcomeCallingNoClock`].
--|
--| For a part that performs less, or a `() => …` that joins two parts, write this
--| one. Its row is written out, so each part is moved to the row that the laws
--| ([`Sql.StepsCalling`]) are about. Inside a `Client.given` the same text is moved
--| to a row in another order, which is another program to the checker.
-- `Client.given` is for any row `{Client | e}`, so what stands in it is moved to
-- `Client` and then the rest, in one step; a handler with a written row is moved
-- to that row, sorted, and from there to the other. Two moves are not one by
-- computing where the program isn't known (SW-8769).
@[
  auto.help "to go through the routes of a service that never reads the clock, `Sql.outcomeCallingNoClock now answers (() => …)`; for a handler that calls nobody, `Sql.outcomeAt now (() => …)`, and anything else is handled inside, round the handler"
]
def Sql.outcomeCalling (now: Instant)
    (answers: Http.Client.Answers) (service: () → {Http.Client, Clock, Sql db, Fail, Throw r} a):
    () → {Sql db} Result (Result a r) Text :=
  Sql.outcomeAt now (Sql.Stepping.answered answers 0 service)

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
--|     def advised (expert: Origin) (id: Nat): {Client, Sql Shop, Fail, Throw Text} Text :=
--|       noted id (Client.call Get expert Expert.advice id Text)
--|
--|     --| Any rule that a new job keeps is kept.
--|     theorem advisedSteps ∀ (rule: Shop → Prop) (expert: Origin) (id: Nat)
--|         (added: ∀ (advice: Text) => (Jobs.table.insert { id, advice }).Keeps rule):
--|         Sql.StepsCalling rule (() => advised expert id) :=
--|       Sql.StepsCalling.callThenSql [call := () => Client.call Get expert Expert.advice id Text] [next := noted id] (match
--|         | Err _ => _ => byComputing
--|         | Ok advice => now kept => (added advice).step kept (saved := byComputing) (refused := _ => .impossible))
--|
--|     --| Many jobs in one request, and how many there were.
--|     def advisedAll (expert: Origin) (ids: List Nat): {Client, Clock, Sql Shop, Fail, Throw Text} Nat :=
--|       (ids.map (id => advised expert id)).length
--|
--|     theorem advisedAllSteps ∀ (rule: Shop → Prop) (expert: Origin) (ids: List Nat)
--|         (added: ∀ (id: Nat) (advice: Text) => (Jobs.table.insert { id, advice }).Keeps rule):
--|         Sql.StepsCalling rule (() => advisedAll expert ids) :=
--|       Sql.StepsCalling.bind
--|         (Sql.StepsCalling.map (id => advisedSteps rule expert id (added id)))
--|         (all _ _ => byComputing)
--|
--| `(advisedAllSteps …).keeps before` is then [`Sql.keeps`]. Where nothing is
--| called, `_ _ now kept => …` goes on as for [`Sql.Steps`]: the first two are
--| the answers and how many calls were made. A `_ => byComputing` is a program
--| that has refused or failed.
--|
--| **A transaction that decides**, such as one that counts the places and takes
--| the last, keeps the rule only from the state it counted, and so not step by
--| step. [`Sql.keepsThenCalling`] joins a proof of it as a whole to a
--| `Sql.StepsCalling` of what the handler does next.
--|
--| **The program's row** has to be this one, or [`Sql.WorkerSteps`]'s: with
--| fewer, most of the laws don't fit it. For one that calls and reads no clock,
--| `{Client, Sql db, Fail, Throw r}`, there are [`Sql.StepsCalling.callThenSql`],
--| as above, and [`Sql.StepsCalling.callNoClock`]. A part that makes no calls
--| keeps the type it has, and is proved with the laws for that:
--|
--| | The part performs | Its proof | Carried here by |
--| |---|---|---|
--| | `{Clock, Sql db, Fail, Throw r}` | [`Sql.StepsWithClock`] | [`Sql.StepsCalling.noCalls`] |
--| | `{Sql db, Fail, Throw r}` | [`Sql.Steps`] | [`Sql.StepsCalling.noCallsOrClock`] |
--| | `{Clock, Sql db, Fail}` | [`Sql.StepsWithClock`] | [`Sql.StepsCalling.noCallsOrThrow`] |
--| | `{Sql db, Fail}` | [`Sql.Steps`] | [`Sql.StepsCalling.onlySql`] |
--|
--| Take one of them, and not one after another: a part that is moved twice is
--| another program to the checker.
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

--| For the proof of [`Sql.StepsCalling.bind`]. Proof idea: induction on the
--| first part. Its calls are answered by `answers`, each leaving one call fewer,
--| and its other operations are the whole program's until it ends; then `after`
--| speaks of any number of calls made.
theorem Sql.StepsCalling.bindFrom ∀ (rule: db → Prop) (answers: Http.Client.Answers) (made: Nat)
    (first: () → {Http.Client, Clock, Sql db, Fail, Throw r} b)
    (next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ()))
    (steps: Sql.StepsWithClock rule (Sql.Stepping.answered answers made first))
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsWithClock rule (Sql.Stepping.answered answers made (() => next (first ()))) :=
  match reify first with
    | return x => after x answers made
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Http.Client.send asked, k =>
      match tree with
        | AlwaysCall later =>
          Sql.StepsCalling.bindFrom rule answers
            (made + 1)
            (() => k (answers made asked))
            next
            (later (answers made asked))
            steps
            after
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => time =>
          Sql.StepsCalling.bindFrom rule answers made (() => k time) next (later time) (steps time) after
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => soFar =>
          Sql.StepsCalling.bindFrom rule answers made (() => k soFar) next (later soFar) (steps soFar) after
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later =>
          match
            | () => Sql.StepsCalling.bindFrom rule answers made (() => k ()) next (later ()) (steps ()) after
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.StepsCalling.bindFrom rule answers made
            (() => k (Known now way))
            next
            (later (Known now way))
            (steps now way kept)
            after
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := steps now kept
          match write.apply now with
            | Ok _ => (
              was.left,
              Sql.StepsCalling.bindFrom rule answers made
                (() => k (Ok (Ok ())))
                next
                (later (Ok (Ok ())))
                was.right
                after
            )
            | Err clash =>
              Sql.StepsCalling.bindFrom rule answers made
                (() => k (Ok (Err clash)))
                next
                (later (Ok (Err clash)))
                was
                after
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := steps now way kept
          match add.onModel way now with
            | Ok (key, _) => (
              was.left,
              Sql.StepsCalling.bindFrom rule answers made
                (() => k (Ok (Ok key)))
                next
                (later (Ok (Ok key)))
                was.right
                after
            )
            | Err clash =>
              Sql.StepsCalling.bindFrom rule answers made
                (() => k (Ok (Err clash)))
                next
                (later (Ok (Err clash)))
                was
                after
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => steps
            | Begin _ => Sql.StepsCalling.bindFrom rule answers made (() => k (Ok ())) next (later (Ok ())) steps after
            | _ => Sql.StepsCalling.bindFrom rule answers made (() => k (Ok ())) next (later (Ok ())) steps after

--| At a part with a proof of its own, `steps`, such as a loop or a function that
--| calls another service and writes: the rest is to keep the rule whatever the
--| part came to. For a part that calls nobody `steps` is
--| [`Sql.StepsCalling.noCalls`] of what was proved of it, and for one that does
--| nothing but call there is [`Sql.StepsCalling.call`]. For what a program does
--| after a loop, `steps` is the loop's law:
--| `Sql.StepsCalling.bind (Sql.StepsCalling.forEach (id => advisedSteps id)) (_ => …)`.
theorem Sql.StepsCalling.bind ∀ [rule: db → Prop] [first: () → {Http.Client, Clock, Sql db, Fail, Throw r} b]
    [next: b → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsCalling rule first)
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (() => next (first ())) :=
  answers made =>
    Sql.StepsCalling.bindFrom rule answers made first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
      (steps answers made)
      after

--| [`Sql.Steps.ifElse`] for a program that calls other services.
theorem Sql.StepsCalling.ifElse ∀ [rule: db → Prop]
    [asked: Bool] [yes no: () → {Http.Client, Clock, Sql db, Fail, Throw r} a]
    (whenTrue: Sql.StepsCalling rule yes)
    (whenFalse: Sql.StepsCalling rule no):
    Sql.StepsCalling rule (() => if asked then yes () else no ()) :=
  match asked with
    | True => whenTrue
    | False => whenFalse

--| Answering the calls of a program does nothing to one without any.
theorem Sql.Stepping.answeredNone ∀ (answers: Http.Client.Answers)
    (made: Nat) (prog: () → {Clock, Sql db, Fail, Throw r} a):
    Sql.Stepping.answered answers made (() => prog ()) () = prog () :=
  Effect.passes (Sql.Stepping.answered answers made) cases

--| The law to carry the proof of a part that makes no calls over to a program
--| that also calls another service: the rest of the program after its last call,
--| say. The part may read the clock.
theorem Sql.StepsCalling.noCalls ∀ [rule: db → Prop] [prog: () → {Clock, Sql db, Fail, Throw r} a]
    (steps: Sql.StepsWithClock rule prog):
    Sql.StepsCalling rule (() => prog ()) :=
  answers made => rewrite Sql.Stepping.answeredNone answers made prog then steps

--| `prog` in the row of a program that reads the clock and calls other services
--| as well.
def Sql.Stepping.calling (prog: () → {Sql db, Fail, Throw r} a) (): {Http.Client, Clock, Sql db, Fail, Throw r} a :=
  prog ()

--| `prog` in the row of a handler that calls other services.
def Sql.Stepping.callingTimed (prog: () → {Clock, Sql db, Fail, Throw r} a) ():
    {Http.Client, Clock, Sql db, Fail, Throw r} a :=
  prog ()

--| Answering the calls of a program that makes none and doesn't read the clock
--| leaves the program.
theorem Sql.Stepping.answeredTimed ∀ (answers: Http.Client.Answers) (made: Nat) (prog: () → {Sql db, Fail, Throw r} a):
    Sql.Stepping.answered answers made (() => prog ()) () = Sql.Stepping.toldTime prog () :=
  Effect.passesInto (Sql.Stepping.answered answers made) cases

--| A program that never refuses, moved by way of the row of one that may.
theorem Sql.Stepping.callingSame ∀ [r: Type] (prog: () → {Sql db, Fail} a):
    Sql.Stepping.calling [r := r] (() => prog ()) () = prog () :=
  Effect.passesInto (Sql.Stepping.calling [r := r]) cases

--| [`Sql.Stepping.callingSame`] for one that reads the clock.
theorem Sql.Stepping.callingTimedSame ∀ [r: Type] (prog: () → {Clock, Sql db, Fail} a):
    Sql.Stepping.callingTimed [r := r] (() => prog ()) () = prog () :=
  Effect.passesInto (Sql.Stepping.callingTimed [r := r]) cases

--| [`Sql.StepsCalling.noCalls`] for a part that doesn't read the clock either.
--| Its own type says no more than it does, `{Sql db, Fail, Throw r}`, and its
--| proof is a [`Sql.Steps`].
theorem Sql.StepsCalling.noCallsOrClock ∀ [rule: db → Prop] [prog: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Steps rule prog):
    Sql.StepsCalling rule (() => prog ()) :=
  answers made => rewrite Sql.Stepping.answeredTimed answers made prog then Sql.Steps.withClock steps

--| [`Sql.StepsCalling.noCalls`] for a part that never refuses,
--| `{Clock, Sql db, Fail}`. The laws about loops don't fit such a part (see
--| [`Sql.Steps`]).
theorem Sql.StepsCalling.noCallsOrThrow ∀ [r: Type] [rule: db → Prop] [prog: () → {Clock, Sql db, Fail} a]
    (steps: Sql.StepsWithClock [r := r] rule (() => prog ())):
    Sql.StepsCalling [r := r] rule (() => prog ()) :=
  rewrite <- Sql.Stepping.callingTimedSame [r := r] prog then Sql.StepsCalling.noCalls steps

--| [`Sql.StepsCalling.noCalls`] for a part that does nothing but use the
--| database, `{Sql db, Fail}`: it reads no clock and never refuses. The laws
--| about loops don't fit such a part (see [`Sql.Steps`]).
theorem Sql.StepsCalling.onlySql ∀ [r: Type] [rule: db → Prop] [prog: () → {Sql db, Fail} a]
    (steps: Sql.Steps [r := r] rule (() => prog ())):
    Sql.StepsCalling [r := r] rule (() => prog ()) :=
  rewrite <- Sql.Stepping.callingSame [r := r] prog then Sql.StepsCalling.noCallsOrClock steps

--| A program keeps the rule whatever is made of its answer: what an
--| [`Http.Route.serving`] does with its handler's, say, which it writes as the
--| endpoint says. [`Sql.keepsMap`], for the steps.
theorem Sql.StepsCalling.mapAnswer ∀ [rule: db → Prop]
    [prog: () → {Http.Client, Clock, Sql db, Fail, Throw r} a] [f: a → b]
    (steps: Sql.StepsCalling rule prog):
    Sql.StepsCalling rule (() => f (prog ())) :=
  Sql.StepsCalling.bind [next := x => f x] steps (_ _ _ => byComputing)

--| A program that calls and reads no clock, in the row of [`Sql.StepsCalling`].
def Sql.Stepping.unclocked (prog: () → {Http.Client, Sql db, Fail, Throw r} a) ():
    {Http.Client, Clock, Sql db, Fail, Throw r} a :=
  prog ()

--| [`Sql.outcomeCalling`] for a service of which no handler reads the clock, so
--| that its type names none. For one such handler of a service that does read it,
--| [`Sql.outcomeCalling`] says the same, and the laws named `NoClock` fit both.
--| It is where all the routes are gone through that this one has to be written:
--|
--|     Http.Routes.everyHandler _ request
--|       (answer => Sql.keeps rule shop way (Sql.outcomeCallingNoClock now answers answer))
--|       …
@[
  auto.help "for a handler that reads the clock as well, `Sql.outcomeCalling now answers (() => …)`, and anything else is handled inside, round the handler"
]
def Sql.outcomeCallingNoClock (now: Instant)
    (answers: Http.Client.Answers) (service: () → {Http.Client, Sql db, Fail, Throw r} a):
    () → {Sql db} Result (Result a r) Text :=
  Sql.outcomeCalling now answers (Sql.Stepping.unclocked service)

--| For the proof of [`Sql.StepsCalling.callNoClock`], as
--| [`Sql.StepsCalling.callFrom`].
theorem Sql.StepsCalling.callNoClockFrom ∀ (rule: db → Prop)
    (call: () → {Http.Client} b) (next: b → {Http.Client, Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (call ()))
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (Sql.Stepping.unclocked (() => next (call ()))) :=
  answers made =>
    match reify call with
      | return x => after x answers made
      | Http.Client.send asked, k =>
        match tree with
          | AlwaysCall later =>
            Sql.StepsCalling.callNoClockFrom rule (() => k (answers made asked)) next (later _) after answers (made + 1)

--| [`Sql.StepsCalling.call`] for a program whose type names no `Clock`,
--| `{Http.Client, Sql db, Fail, Throw r}`. If nothing after the call calls
--| again, [`Sql.StepsCalling.callThenSql`] asks for less.
theorem Sql.StepsCalling.callNoClock ∀ [rule: db → Prop]
    [call: () → {Http.Client} b] [next: b → {Http.Client, Sql db, Fail, Throw r} a]
    (after: ∀ (x: b) => Sql.StepsCalling rule (() => next x)):
    Sql.StepsCalling rule (Sql.Stepping.unclocked (() => next (call ()))) :=
  Sql.StepsCalling.callNoClockFrom rule call next
    (Effect.Always.tree (x => Unit) (call ()) (Effect.alwaysUnit (call ())))
    after

--| [`Sql.Stepping.answered`] for a program that reads no clock.
def Sql.Stepping.answeredUnclocked (answers: Http.Client.Answers) (made: Nat)
    (prog: () → {Http.Client, Sql db, Fail, Throw r} a) ():
    {Clock, Sql db, Fail, Throw r} a :=
  Sql.Stepping.answered answers made (Sql.Stepping.unclocked prog) ()

--| [`Sql.Stepping.answeredTimed`], moved by way of the row without a clock.
theorem Sql.Stepping.answeredUnclockedNone ∀ (answers: Http.Client.Answers)
    (made: Nat) (prog: () → {Sql db, Fail, Throw r} a):
    Sql.Stepping.answeredUnclocked answers made (() => prog ()) () = Sql.Stepping.toldTime prog () :=
  Effect.passesInto (Sql.Stepping.answeredUnclocked answers made) cases

--| A handler that calls another service, and after that only uses the database:
--| `linked id (ask api id)`, say. Its type is
--| `{Http.Client, Sql db, Fail, Throw r}` and `next`'s is
--| `{Sql db, Fail, Throw r}`, so that neither names what it doesn't do, and
--| `after` is a [`Sql.Steps`] for whatever the call came to. Name both parts,
--| `[call := () => ask api id] [next := linked id]`.
--|
--| A handler that also reads the clock, or that calls again, has
--| [`Sql.StepsCalling.call`].
theorem Sql.StepsCalling.callThenSql ∀ [rule: db → Prop]
    [call: () → {Http.Client} b] [next: b → {Sql db, Fail, Throw r} a]
    (after: ∀ (x: b) => Sql.Steps rule (() => next x)):
    Sql.StepsCalling rule (Sql.Stepping.unclocked (() => next (call ()))) :=
  Sql.StepsCalling.callNoClock [next := x => next x] (x answers made =>
    let steps: Sql.StepsWithClock rule (() => Sql.Stepping.answeredUnclocked answers made (() => next x) ()) :=
      rewrite Sql.Stepping.answeredUnclockedNone answers made (() => next x) then Sql.Steps.withClock (after x)
    steps)

--| A program that is a `map` whose function calls other services: each step
--| keeps the rule if each step of the function does, for any element, whatever
--| its calls are answered.
theorem Sql.StepsCalling.map ∀ [rule: db → Prop] [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail, Throw r} b]
    (each: ∀ (x: a) => Sql.StepsCalling rule (() => f x)):
    Sql.StepsCalling rule (() => xs.map f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] => Sql.StepsCalling.bind [first := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.StepsCalling.bind
        [first := () => rest.map f]
        [next := all => [y, ..all]]
        (Sql.StepsCalling.map [f := f] each)
        (all _ _ => byComputing))

--| [`Sql.StepsCalling.map`] for a `filterMap`.
theorem Sql.StepsCalling.filterMap ∀ [rule: db → Prop]
    [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail, Throw r} Option b]
    (each: ∀ (x: a) => Sql.StepsCalling rule (() => f x)):
    Sql.StepsCalling rule (() => xs.filterMap f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] =>
      Sql.StepsCalling.bind [first := () => f x] [next := y => List.consSome y (rest.filterMap f)] (each x) (y =>
        Sql.StepsCalling.bind
          [first := () => rest.filterMap f]
          [next := all => List.consSome y all]
          (Sql.StepsCalling.filterMap [f := f] each)
          (all _ _ => byComputing))

--| [`Sql.StepsCalling.map`] for a `forEach`.
--|
--| Give the loop a lambda, `jobs.forEach (job => note job)`. With the bare name of a
--| function that performs less than the program, `jobs.forEach note`, the loop
--| itself has `note`'s row and is moved as a whole, and none of the laws for loops
--| is about a loop that was moved.
theorem Sql.StepsCalling.forEach ∀ [rule: db → Prop]
    [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail, Throw r} ()]
    (each: ∀ (x: a) => Sql.StepsCalling rule (() => f x)):
    Sql.StepsCalling rule (() => xs.forEach f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] => Sql.StepsCalling.bind [first := () => f x] [next := _ => rest.forEach f] (each x) (_ =>
      Sql.StepsCalling.forEach [f := f] each)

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
--|
--| The row has to be this one. A worker that performs `Emit` for its log has no
--| law for its loops, so let it return its lines, `{Http.Client, Clock, Sql db, Fail} List Text`,
--| and print them outside. One without a loop can be followed with its log thrown
--| away: `Sql.WorkerSteps rule (() => Emit.forEach (_ => ()) (() => work ()))`.
-- (docs/proposals/laws-across-abilities.md §8)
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

--| For the proof of [`Sql.WorkerSteps.bind`], as [`Sql.StepsCalling.bindFrom`].
theorem Sql.WorkerSteps.bindFrom ∀ (rule: db → Prop) (answers: Http.Client.Answers) (made: Nat)
    (first: () → {Http.Client, Clock, Sql db, Fail} b) (next: b → {Http.Client, Clock, Sql db, Fail} a)
    (tree: Effect.AlwaysTree (x => Unit) (first ()))
    (steps: Sql.StepsWithClock [r := Empty] rule (() => Sql.Stepping.worked answers made first ()))
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.StepsWithClock [r := Empty] rule (() => Sql.Stepping.worked answers made (() => next (first ())) ()) :=
  match reify first with
    | return x => after x answers made
    | Fail.stop _, _ => .impossible
    | Http.Client.send asked, k =>
      match tree with
        | AlwaysCall later =>
          Sql.WorkerSteps.bindFrom rule answers
            (made + 1)
            (() => k (answers made asked))
            next
            (later (answers made asked))
            steps
            after
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => time =>
          Sql.WorkerSteps.bindFrom rule answers made (() => k time) next (later time) (steps time) after
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => soFar =>
          Sql.WorkerSteps.bindFrom rule answers made (() => k soFar) next (later soFar) (steps soFar) after
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later =>
          match
            | () => Sql.WorkerSteps.bindFrom rule answers made (() => k ()) next (later ()) (steps ()) after
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.WorkerSteps.bindFrom rule answers made
            (() => k (Known now way))
            next
            (later (Known now way))
            (steps now way kept)
            after
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := steps now kept
          match write.apply now with
            | Ok _ => (
              was.left,
              Sql.WorkerSteps.bindFrom rule answers made
                (() => k (Ok (Ok ())))
                next
                (later (Ok (Ok ())))
                was.right
                after
            )
            | Err clash =>
              Sql.WorkerSteps.bindFrom rule answers made
                (() => k (Ok (Err clash)))
                next
                (later (Ok (Err clash)))
                was
                after
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := steps now way kept
          match add.onModel way now with
            | Ok (key, _) => (
              was.left,
              Sql.WorkerSteps.bindFrom rule answers made
                (() => k (Ok (Ok key)))
                next
                (later (Ok (Ok key)))
                was.right
                after
            )
            | Err clash =>
              Sql.WorkerSteps.bindFrom rule answers made
                (() => k (Ok (Err clash)))
                next
                (later (Ok (Err clash)))
                was
                after
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => steps
            | Begin _ => Sql.WorkerSteps.bindFrom rule answers made (() => k (Ok ())) next (later (Ok ())) steps after
            | _ => Sql.WorkerSteps.bindFrom rule answers made (() => k (Ok ())) next (later (Ok ())) steps after

--| [`Sql.StepsCalling.bind`] for a worker: at a part with a proof of its own,
--| `steps`, the rest is to keep the rule whatever the part came to.
theorem Sql.WorkerSteps.bind ∀ [rule: db → Prop]
    [first: () → {Http.Client, Clock, Sql db, Fail} b] [next: b → {Http.Client, Clock, Sql db, Fail} a]
    (steps: Sql.WorkerSteps rule first)
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.WorkerSteps rule (() => next (first ())) :=
  answers made =>
    Sql.WorkerSteps.bindFrom rule answers made first next
      (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
      (steps answers made)
      after

--| Answering the calls of a worker does nothing to one without any.
theorem Sql.Stepping.workedNone ∀ (answers: Http.Client.Answers) (made: Nat) (prog: () → {Clock, Sql db, Fail} a):
    Sql.Stepping.worked answers made (() => prog ()) () = prog () :=
  Effect.passes (Sql.Stepping.worked answers made) cases

--| [`Sql.StepsCalling.noCalls`] for a worker: a part that makes no calls and has
--| a proof of its own.
theorem Sql.WorkerSteps.noCalls ∀ [rule: db → Prop] [prog: () → {Clock, Sql db, Fail} a]
    (steps: Sql.StepsWithClock [r := Empty] rule (() => prog ())):
    Sql.WorkerSteps rule (() => prog ()) :=
  answers made => rewrite Sql.Stepping.workedNone answers made prog then steps

--| [`Sql.Stepping.worked`] in the row that [`Sql.StepsWithClock`] is about.
@[allow "unused-ability"] -- the row that `Sql.StepsWithClock` is about
def Sql.Stepping.workedInRow (answers: Http.Client.Answers) (made: Nat)
    (work: () → {Http.Client, Clock, Sql db, Fail} a) ():
    {Clock, Sql db, Fail, Throw Empty} a :=
  Sql.Stepping.worked answers made work ()

--| [`Sql.Stepping.workedNone`] for a part that doesn't read the clock either.
theorem Sql.Stepping.workedInRowNone ∀ (answers: Http.Client.Answers) (made: Nat) (prog: () → {Sql db, Fail} a):
    Sql.Stepping.workedInRow answers made (() => prog ()) () = prog () :=
  Effect.passesInto (Sql.Stepping.workedInRow answers made) cases

--| [`Sql.StepsCalling.onlySql`] for a worker: a part that does nothing but use
--| the database, `{Sql db, Fail}`.
theorem Sql.WorkerSteps.onlySql ∀ [rule: db → Prop] [prog: () → {Sql db, Fail} a]
    (steps: Sql.Steps [r := Empty] rule (() => prog ())):
    Sql.WorkerSteps rule (() => prog ()) :=
  answers made =>
    let kept: Sql.StepsWithClock rule (() => Sql.Stepping.workedInRow answers made (() => prog ()) ()) :=
      rewrite Sql.Stepping.workedInRowNone answers made prog then Sql.StepsWithClock.onlySql steps
    kept

--| A worker that calls and reads no clock, in the row of [`Sql.WorkerSteps`].
def Sql.Stepping.unclockedWork (work: () → {Http.Client, Sql db, Fail} a) (): {Http.Client, Clock, Sql db, Fail} a :=
  work ()

--| For the proof of [`Sql.WorkerSteps.callNoClock`], as
--| [`Sql.WorkerSteps.callFrom`].
theorem Sql.WorkerSteps.callNoClockFrom ∀ (rule: db → Prop)
    (call: () → {Http.Client} b) (next: b → {Http.Client, Sql db, Fail} a)
    (tree: Effect.AlwaysTree (x => Unit) (call ()))
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.WorkerSteps rule (Sql.Stepping.unclockedWork (() => next (call ()))) :=
  answers made =>
    match reify call with
      | return x => after x answers made
      | Http.Client.send asked, k =>
        match tree with
          | AlwaysCall later =>
            Sql.WorkerSteps.callNoClockFrom rule (() => k (answers made asked)) next (later _) after answers (made + 1)

--| [`Sql.StepsCalling.callNoClock`] for a worker, `{Http.Client, Sql db, Fail}`.
theorem Sql.WorkerSteps.callNoClock ∀ [rule: db → Prop]
    [call: () → {Http.Client} b] [next: b → {Http.Client, Sql db, Fail} a]
    (after: ∀ (x: b) => Sql.WorkerSteps rule (() => next x)):
    Sql.WorkerSteps rule (Sql.Stepping.unclockedWork (() => next (call ()))) :=
  Sql.WorkerSteps.callNoClockFrom rule call next
    (Effect.Always.tree (x => Unit) (call ()) (Effect.alwaysUnit (call ())))
    after

--| [`Sql.Stepping.workedInRow`] for a worker that reads no clock.
@[allow "unused-ability"] -- the row that `Sql.StepsWithClock` is about
def Sql.Stepping.workedUnclocked (answers: Http.Client.Answers) (made: Nat)
    (work: () → {Http.Client, Sql db, Fail} a) ():
    {Clock, Sql db, Fail, Throw Empty} a :=
  Sql.Stepping.worked answers made (Sql.Stepping.unclockedWork work) ()

--| [`Sql.Stepping.workedInRowNone`], moved by way of the row without a clock.
theorem Sql.Stepping.workedUnclockedNone ∀ (answers: Http.Client.Answers) (made: Nat) (prog: () → {Sql db, Fail} a):
    Sql.Stepping.workedUnclocked answers made (() => prog ()) () = prog () :=
  Effect.passesInto (Sql.Stepping.workedUnclocked answers made) cases

--| [`Sql.StepsCalling.callThenSql`] for a worker: it calls, and after that only
--| uses the database. The two parts are `{Http.Client}` and `{Sql db, Fail}`.
theorem Sql.WorkerSteps.callThenSql ∀ [rule: db → Prop] [call: () → {Http.Client} b] [next: b → {Sql db, Fail} a]
    (after: ∀ (x: b) => Sql.Steps [r := Empty] rule (() => next x)):
    Sql.WorkerSteps rule (Sql.Stepping.unclockedWork (() => next (call ()))) :=
  Sql.WorkerSteps.callNoClock [next := x => next x] (x answers made =>
    let steps: Sql.StepsWithClock rule (() => Sql.Stepping.workedUnclocked answers made (() => next x) ()) :=
      rewrite Sql.Stepping.workedUnclockedNone answers made (() => next x) then Sql.StepsWithClock.onlySql (after x)
    steps)

--| [`Sql.StepsCalling.mapAnswer`] for a worker.
theorem Sql.WorkerSteps.mapAnswer ∀ [rule: db → Prop] [prog: () → {Http.Client, Clock, Sql db, Fail} a] [f: a → b]
    (steps: Sql.WorkerSteps rule prog):
    Sql.WorkerSteps rule (() => f (prog ())) :=
  Sql.WorkerSteps.bind [next := x => f x] steps (_ _ _ => byComputing)

--| [`Sql.StepsCalling.map`] for a worker.
theorem Sql.WorkerSteps.map ∀ [rule: db → Prop] [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail} b]
    (each: ∀ (x: a) => Sql.WorkerSteps rule (() => f x)):
    Sql.WorkerSteps rule (() => xs.map f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] => Sql.WorkerSteps.bind [first := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.WorkerSteps.bind
        [first := () => rest.map f]
        [next := all => [y, ..all]]
        (Sql.WorkerSteps.map [f := f] each)
        (all _ _ => byComputing))

--| A worker's round over what waits, as a `filterMap` whose function calls
--| another service: each step keeps the rule if each step of the function does,
--| for any element, whatever its calls are answered. A round that reads what
--| waits first is followed past the read:
--|
--|     answers made now way kept => Sql.WorkerSteps.filterMap (order => collectSteps order.id) answers made
theorem Sql.WorkerSteps.filterMap ∀ [rule: db → Prop] [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail} Option b]
    (each: ∀ (x: a) => Sql.WorkerSteps rule (() => f x)):
    Sql.WorkerSteps rule (() => xs.filterMap f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] =>
      Sql.WorkerSteps.bind [first := () => f x] [next := y => List.consSome y (rest.filterMap f)] (each x) (y =>
        Sql.WorkerSteps.bind
          [first := () => rest.filterMap f]
          [next := all => List.consSome y all]
          (Sql.WorkerSteps.filterMap [f := f] each)
          (all _ _ => byComputing))

--| [`Sql.WorkerSteps.map`] for a `forEach`. As with [`Sql.StepsCalling.forEach`],
--| write `jobs.forEach (job => note job)`, not `jobs.forEach note`, where `note`
--| performs less than the worker.
theorem Sql.WorkerSteps.forEach ∀ [rule: db → Prop] [xs: List a] [f: a → {Http.Client, Clock, Sql db, Fail} ()]
    (each: ∀ (x: a) => Sql.WorkerSteps rule (() => f x)):
    Sql.WorkerSteps rule (() => xs.forEach f) :=
  match xs with
    | [] => _ _ => byComputing
    | [x, ..rest] => Sql.WorkerSteps.bind [first := () => f x] [next := _ => rest.forEach f] (each x) (_ =>
      Sql.WorkerSteps.forEach [f := f] each)

--| Whatever the other services answer, or fail to, a worker keeps the rule,
--| beside others that keep it.
theorem Sql.WorkerSteps.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [answers: Http.Client.Answers] [work: () → {Http.Client, Clock, Sql db, Fail} a]
    (steps: Sql.WorkerSteps rule work) (before: rule start):
    Sql.keeps rule start way (Sql.workerOutcome now answers work) :=
  Sql.StepsWithClock.keeps (steps answers 0) before
