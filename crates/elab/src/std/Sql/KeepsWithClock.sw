-- A handler that doesn't read the clock, in a service where another does: what
-- was proved of it with `Sql.outcome` holds with `Sql.outcomeAt`. A file of its
-- own, so that only the proofs that use it load it.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known)
import Sql.Mark (Begin, Unmeant)

--| Two programs that go on alike from an operation go on alike from the piece
--| the operation is in.
theorem Sql.Pieces.World.nextSame ∀ (inside: Sql.Pieces.World db) (one other: Sql.Pieces.World db → Sql.Pieces db a)
    (same: ∀ (inside: Sql.Pieces.World db) => one inside = other inside):
    inside.next one = inside.next other :=
  Eq.cong (step => inside.next step) (Quot.funext _ _ one other same)

--| [`Sql.outcomeAt`] on a clock that has paused for `paused` microseconds.
def Sql.Stepping.outcomeFrom (now: Instant) (paused: Nat) (service: () → {Throw r, Fail, Clock, Sql db} a) ():
    {Sql db} Result (Result a r) Text :=
  Sql.Stepping.clockFrom now paused (() => Fail.toResult (() => Throw.toResult service))

--| For the proof of [`Sql.piecesWithClock`]: the same from the middle of a
--| piece, on a clock that has paused for `paused` microseconds. Proof idea:
--| induction on the program. It never asks the clock, so each operation is the
--| same one under both handlers, and the programs that go on from it are alike.
theorem Sql.piecesWithClockFrom ∀ (now: Instant) (paused: Nat) (service: () → {Throw r, Fail, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())) (inside: Sql.Pieces.World db):
    Sql.piecesFrom (Sql.Stepping.outcomeFrom now paused (() => service ())) inside
      = Sql.piecesFrom (Sql.outcome service) inside :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => inside.nextSame _ _ (inside =>
          let answer := Known inside.world.now inside.world.way
          Sql.piecesWithClockFrom now paused (() => k answer) (later answer) _)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => inside.nextSame _ _ (inside =>
          match write.apply inside.world.now with
            | Ok _ => Sql.piecesWithClockFrom now paused (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) _
            | Err clash => Sql.piecesWithClockFrom now paused (() => k (Ok (Err clash))) (later (Ok (Err clash))) _)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => inside.nextSame _ _ (inside =>
          match add.onModel inside.world.way inside.world.now with
            | Ok (key, _) => Sql.piecesWithClockFrom now paused (() => k (Ok (Ok key))) (later (Ok (Ok key))) _
            | Err clash => Sql.piecesWithClockFrom now paused (() => k (Ok (Err clash))) (later (Ok (Err clash))) _)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => byComputing
            | Begin _ =>
              inside.nextSame _ _ (inside => Sql.piecesWithClockFrom now paused (() => k (Ok ())) (later (Ok ())) _)
            | _ => Sql.piecesWithClockFrom now paused (() => k (Ok ())) (later (Ok ())) _

--| A handler that doesn't read the clock does the same to the database, piece by
--| piece, and answers the same, whatever time it is run at.
theorem Sql.piecesWithClock ∀ (way: Sql.Way) (now: Instant) (service: () → {Throw r, Fail, Sql db} a) (start: db):
    Sql.pieces way (Sql.outcomeAt now (() => service ())) start = Sql.pieces way (Sql.outcome service) start :=
  Sql.piecesWithClockFrom now 0 service (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ()))) {
    world = { now = start, kept = [], way },
    used = False
  }

--| The law to carry a proof that a handler keeps the rule over to a service that
--| also reads the clock. The handler itself doesn't read it, and the proof still
--| holds: in such a service every handler is run at a time,
--| [`Sql.outcomeAt`], and for this one the time makes no difference:
--|
--|     Http.Route.onKeeps _ _ _ _ _ (new => Sql.keepsWithClock (addedKeeps firm way new before)) (error refused => before)
--|
--| where `addedKeeps` says `Sql.keeps … (Sql.outcome (() => added new))`. For a
--| handler that only reads there is [`Sql.OnlyReads.withClock`].
theorem Sql.keepsWithClock ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcomeAt now (() => service ())) :=
  rewrite Sql.piecesWithClock way now service start then kept

--| [`Sql.keepsWithClock`], of a promise about the answer as well.
theorem Sql.keepsAnsweringWithClock ∀ [rule: db → Prop] [holds: db → Result (Result a r) Text → Prop] [start: db]
    [way: Sql.Way] [now: Instant]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keepsAnswering rule holds start way (Sql.outcome service)):
    Sql.keepsAnswering rule holds start way (Sql.outcomeAt now (() => service ())) :=
  rewrite Sql.piecesWithClock way now service start then kept
