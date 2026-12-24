-- `Sql.StepsThroughFailures`, for `Sql.keepsThroughFailures`: a program each of
-- whose operations keeps the rule, whatever state it finds and whichever of
-- them fail, keeps it. A file of its own, so that proofs with no failures in
-- them don't load it; the laws for a program's parts are in Steps.sw.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known, Broken)
import Sql.Attempts (Last, Then, OrEnds, OrGoesOn)
import Sql.Mark (Begin, Commit, TakeBack, Spoil)

--| A piece that keeps the rule, or if it fails, a program that does.
theorem Sql.Attempts.orFailsKeeps ∀ (well failed: Sql.Attempts db a) (rule: db → Prop) (ends: db → a → Prop)
    (keeps: well.Keeps rule ends (kept _ => kept)) (keepsFailed: failed.Keeps rule ends (kept _ => kept)):
    (well.orFails failed).Keeps rule ends (kept _ => kept) :=
  match failed with
    | Last _ _ => keeps
    | Then _ _ => (keeps, keepsFailed.right)
    | OrEnds _ _ => (keeps, now why kept => keepsFailed)
    | OrGoesOn _ _ => (keeps, now why kept => keepsFailed)

--| An operation keeps the rule, whether it is a piece of its own, which may
--| fail, or part of an open transaction, which may not: there it goes well,
--| and what is known of its failing isn't used.
theorem Sql.Attempts.World.attemptKeeps ∀ (inside: Sql.Attempts.World db)
    (well: Sql.Attempts.World db → Sql.Attempts db a) (failed: Text → Sql.Attempts.World db → Sql.Attempts db a)
    (rule: db → Prop) (ends: db → a → Prop) (ruled: inside.world.Ruled rule)
    (on: ∀ (inside: Sql.Attempts.World db) => inside.world.Ruled rule → (well inside).Keeps rule ends (kept _ => kept))
    (onFailed: ∀ (why: Text) (inside: Sql.Attempts.World db) => inside.world.Ruled rule
      → (failed why inside).Keeps rule ends (kept _ => kept)):
    (inside.attempt well failed).Keeps rule ends (kept _ => kept) :=
  match inside with
    | { world = { now, kept = [first, ..rest], way }, used, why } =>
      on { world = { now, kept = [first, ..rest], way }, used, why } ruled
    | { world = { now, kept = [], way }, used = False, why } =>
      let begun: Sql.Attempts.World db := { world = { now, kept = [], way }, used = True, why }
      Sql.Attempts.orFailsKeeps
        (well begun)
        (failed why begun.failed)
        rule
        ends
        (on begun ruled)
        (onFailed why begun.failed ruled)
    | { world = { now, kept = [], way }, used = True, why = _ } => (
      ruled.left,
      later why isRuled =>
        let begun: Sql.Attempts.World db := { world = { now = later, kept = [], way }, used = True, why }
        let nowRuled: begun.world.Ruled rule := (isRuled, state none => Void.impossible none)
        Sql.Attempts.orFailsKeeps
          (well begun)
          (failed why begun.failed)
          rule
          ends
          (on begun nowRuled)
          (onFailed why begun.failed nowRuled)
    )

--| For the proof of [`Sql.Stepping.keepsThrough`]: the same from the middle of
--| a piece. Proof idea: induction on the program, as for
--| [`Sql.Stepping.keepsFrom`]; the program after a failure is one of those its
--| steps were followed to as well.
theorem Sql.Stepping.keepsThroughFrom ∀ (rule: db → Prop) (prog: () → {Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (inside: Sql.Attempts.World db) (ruled: inside.world.Ruled rule)
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps True rule prog)):
    (Sql.attemptsFrom prog inside).Keeps rule (left _ => rule left) (kept _ => kept) :=
  match reify prog with
    | return x => ruled.left
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          inside.attemptKeeps _ _ rule _ ruled
            (on isRuled =>
              Sql.Stepping.keepsThroughFrom rule
                (() => k (Known on.world.now on.world.way))
                (later (Known on.world.now on.world.way))
                on
                isRuled
                (steps.left on.world.now on.world.way isRuled.left))
            (why on isRuled =>
              Sql.Stepping.keepsThroughFrom rule
                (() => k (Broken why))
                (later (Broken why))
                on
                isRuled
                (steps.right why))
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          inside.attemptKeeps _ _ rule _ ruled
            (on isRuled =>
              let was := steps.left on.world.now isRuled.left
              match write.apply on.world.now with
                | Ok after =>
                  Sql.Stepping.keepsThroughFrom rule
                    (() => k (Ok (Ok ())))
                    (later (Ok (Ok ())))
                    { on | world = { on.world | now = after } }
                    (was.left, isRuled.right)
                    was.right
                | Err clash =>
                  Sql.Stepping.keepsThroughFrom rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) on isRuled was)
            (why on isRuled =>
              Sql.Stepping.keepsThroughFrom rule (() => k (Err why)) (later (Err why)) on isRuled (steps.right why))
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          inside.attemptKeeps _ _ rule _ ruled
            (on isRuled =>
              let was := steps.left on.world.now on.world.way isRuled.left
              match add.onModel on.world.way on.world.now with
                | Ok (key, after) =>
                  Sql.Stepping.keepsThroughFrom rule
                    (() => k (Ok (Ok key)))
                    (later (Ok (Ok key)))
                    { on | world = { on.world | now = after, way = on.world.way.next } }
                    (was.left, isRuled.right)
                    was.right
                | Err clash =>
                  Sql.Stepping.keepsThroughFrom rule
                    (() => k (Ok (Err clash)))
                    (later (Ok (Err clash)))
                    { on | world = { on.world | way = on.world.way.next } }
                    isRuled
                    was)
            (why on isRuled =>
              Sql.Stepping.keepsThroughFrom rule (() => k (Err why)) (later (Err why)) on isRuled (steps.right why))
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Begin closed =>
              inside.attemptKeeps _ _ rule _ ruled
                (on isRuled =>
                  Sql.Stepping.keepsThroughFrom rule
                    (() => k (Ok ()))
                    (later (Ok ()))
                    { on | world = on.world.marked (Begin closed) }
                    (on.world.markedRuled (Begin closed) rule isRuled)
                    steps.left)
                (why on isRuled =>
                  Sql.Stepping.keepsThroughFrom rule (() => k (Err why)) (later (Err why)) on isRuled (steps.right why))
            | Commit closed =>
              Sql.Stepping.keepsThroughFrom rule
                (() => k (Ok ()))
                (later (Ok ()))
                { inside | world = inside.world.marked (Commit closed) }
                (inside.world.markedRuled (Commit closed) rule ruled)
                steps
            | TakeBack closed =>
              Sql.Stepping.keepsThroughFrom rule
                (() => k (Ok ()))
                (later (Ok ()))
                { inside | world = inside.world.marked (TakeBack closed) }
                (inside.world.markedRuled (TakeBack closed) rule ruled)
                steps
            | Spoil why =>
              Sql.Stepping.keepsThroughFrom rule
                (() => k (Ok ()))
                (later (Ok ()))
                { inside | world = inside.world.marked (Spoil why) }
                (inside.world.markedRuled (Spoil why) rule ruled)
                steps

--| A program each of whose steps keeps the rule, whichever of them fail, keeps
--| it.
theorem Sql.Stepping.keepsThrough ∀ (rule: db → Prop) (start: db) (way: Sql.Way) (why: Text) (prog: () → {Sql db} a)
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps True rule prog)) (before: rule start):
    Sql.keepsThroughFailures rule start way why prog :=
  Sql.Stepping.keepsThroughFrom rule prog
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    { world = { now = start, kept = [], way }, used = False, why }
    (before, (state none => Void.impossible none))
    steps

--| [`Sql.Steps.keeps`] through failures: a program each of whose steps keeps
--| the rule, whichever of its operations fail, keeps it, whatever other
--| requests do meanwhile. It is [`Sql.keepsThroughFailures`] of the program
--| with its refusals and failures answered as a service answers them.
theorem Sql.StepsThroughFailures.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way]
    [why: Text] [service: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.StepsThroughFailures rule service) (before: rule start):
    Sql.keepsThroughFailures rule start way why (() => Fail.toResult (() => Throw.toResult service)) :=
  Sql.Stepping.keepsThrough rule start way why
    (() => Fail.toResult (() => Throw.toResult service))
    (Sql.Steps.handled True rule service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      steps)
    before

--| [`Sql.StepsThroughFailures.keeps`] for a program that may read the clock, run
--| at one moment.
theorem Sql.StepsWithClockThroughFailures.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [why: Text]
    [at: Instant] [service: () → {Sql db, Fail, Clock, Throw r} a]
    (steps: Sql.StepsWithClockThroughFailures rule service) (before: rule start):
    Sql.keepsThroughFailures rule start way why (() =>
      Clock.fixed at (() => Fail.toResult (() => Throw.toResult service))) :=
  Sql.Stepping.keepsThrough rule start way why
    (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult service)))
    (Sql.StepsWithClock.handled True rule at 0 service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      steps)
    before
