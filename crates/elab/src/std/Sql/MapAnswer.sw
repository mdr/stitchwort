-- What is made of a handler's answer, inside the service: `Sql.keepsMap` is
-- about what is done with the outcome of one, outside it. A file of its own, so
-- that only the proofs that use it load it.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Effect.Comp (Call)

--| The outcome of `prog`, with `f` applied to its answer where it gave one.
def Sql.Stepping.mapped (f: a → b) (prog: () → {Sql db} Result (Result a r) Text) ():
    {Sql db} Result (Result b r) Text :=
  (prog ()).map (.map f)

--| For the proof of [`Sql.keepsMapAnswer`]. Proof idea: induction on the
--| program, whose operations are the same until it answers.
theorem Sql.Stepping.outcomeMaps ∀ (f: a → b) (service: () → {Throw r, Fail, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.outcome (() => f (service ())) () = Sql.Stepping.mapped f (Sql.outcome service) () :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeMaps f (() => k y) (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeMaps f (() => k y) (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeMaps f (() => k y) (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeMaps f (() => k y) (later y)))

--| A handler keeps a rule whatever is made of its answer. For a route made
--| from an [`Http.Endpoint`], which writes a response from what the handler
--| gives: a theorem about the handler is its route's proof,
--| `Route.handles (booking => Sql.keepsMapAnswer (bookedKeeps shop way booking before))`.
--|
--| Where the handler reads the clock there is [`Sql.keepsMapAnswerAt`], where it
--| calls another service [`Sql.keepsMapAnswerCalling`], and for
--| one that is followed step by step [`Sql.Steps.mapAnswer`],
--| [`Sql.StepsWithClock.mapAnswer`] and [`Sql.StepsCalling.mapAnswer`]. For one
--| that asks for random bytes there is no such law: state its theorem of what
--| the route does, `Sql.outcomeFrom source (() => Desk.book.write (booked booking))`.
theorem Sql.keepsMapAnswer ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [service: () → {Throw r, Fail, Sql db} a]
    [f: a → b] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcome (() => f (service ()))) :=
  let mapped: Sql.keeps rule start way (() => Sql.Stepping.mapped f (Sql.outcome service) ()) :=
    Sql.keepsMap (.map (.map f)) kept
  let same :=
    Sql.Stepping.outcomeMaps f service (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
  let answered: Sql.keeps rule start way (() => Sql.outcome (() => f (service ())) ()) := rewrite same then mapped
  answered

--| For the proof of [`Sql.keepsMapAnswerAt`]: [`Sql.Stepping.outcomeMaps`] on a
--| clock that has paused for `paused` microseconds.
theorem Sql.Stepping.outcomeAtMaps ∀ (now: Instant) (paused: Nat)
    (f: a → b) (service: () → {Throw r, Fail, Clock, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.Stepping.outcomeFrom now paused (() => f (service ())) ()
      = Sql.Stepping.mapped f (Sql.Stepping.outcomeFrom now paused service) () :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.outcomeAtMaps now paused f (() => k now) (later _)
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.outcomeAtMaps now paused f (() => k (Duration.ofMicros paused)) (later _)
    | Clock.pause length, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.outcomeAtMaps now (paused + length.toMicros) f (() => k ()) (later _)
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeAtMaps now paused f (() => k y) (later y)))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeAtMaps now paused f (() => k y) (later y)))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeAtMaps now paused f (() => k y) (later y)))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Sql.Stepping.outcomeAtMaps now paused f (() => k y) (later y)))

--| [`Sql.keepsMapAnswer`] for a handler that reads the clock.
theorem Sql.keepsMapAnswerAt ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [service: () → {Throw r, Fail, Clock, Sql db} a]
    [f: a → b] (kept: Sql.keeps rule start way (Sql.outcomeAt now service)):
    Sql.keeps rule start way (Sql.outcomeAt now (() => f (service ()))) :=
  let mapped: Sql.keeps rule start way (() => Sql.Stepping.mapped f (Sql.Stepping.outcomeFrom now 0 service) ()) :=
    Sql.keepsMap (.map (.map f)) kept
  let same :=
    Sql.Stepping.outcomeAtMaps now 0 f service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
  let answered: Sql.keeps rule start way (() => Sql.Stepping.outcomeFrom now 0 (() => f (service ())) ()) :=
    rewrite same then mapped
  answered
