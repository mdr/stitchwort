-- Handlers that ask for random bytes: what a statement about one is about, and
-- how what was proved of a handler that asks for none serves in a service where
-- another does. A file of its own, so that only the proofs that use it load it.
namespace Sql
import Effect (Comp)
import Effect.AlwaysTreeOf (AlwaysCall)
import Effect.Comp (Call)

--| [`Sql.outcome`] of a handler that asks for random bytes as well, on the
--| answers `source` gives ([`Entropy.given`]). Said for every `source`, a
--| statement is about whatever the system may give, no bytes included:
--|
--|     theorem signUpKeeps ∀ (shop: Shop) (way: Sql.Way) (source: Entropy.Source) (new: NewOwner) (before: shop.Homed):
--|         Sql.keeps Shop.Homed shop way (Sql.outcomeFrom source (() => signUp new)) :=
--|       match source 0 32 with
--|         | None => before
--|         | Some bytes => …
--|
--| The proof takes the calls one at a time: `source 0 32` answers the first, for
--| 32 bytes, and `source 1 32` the second.
--|
--| In a service where one handler asks for random bytes every handler is run on
--| a source. A theorem about one that doesn't can stay as it is, with
--| [`Sql.outcome`]: [`Sql.keepsWithEntropy`] turns it into the one the service
--| asks for. For a service that reads the clock too there is
--| [`Sql.outcomeAtFrom`].
-- The rows here are written out, as `Sql.outcome`'s is, and each is the row of
-- the service itself: a handler moved from row to row in two steps isn't, by
-- computing, the one moved in one step.
def Sql.outcomeFrom (source: Entropy.Source) (service: () → {Throw r, Fail, Entropy, Sql db} a):
    () → {Sql db} Result (Result a r) Text :=
  Sql.outcome (() => Entropy.given source service)

--| [`Sql.outcomeFrom`] of a handler that reads the clock as well, or
--| [`Sql.outcomeAt`] of one that asks for random bytes as well: on a clock that
--| has stopped at `at`, and on the answers `source` gives.
--|
--| In a service that does both every handler is run so. Of one that does
--| neither, or only reads the clock, what was proved can stay as it is
--| ([`Sql.keepsWithClockAndEntropy`], [`Sql.keepsAtWithEntropy`]). For one that
--| only asks for random bytes state the theorem with this: its proof is the one
--| it would have with [`Sql.outcomeFrom`].
def Sql.outcomeAtFrom (at: Instant) (source: Entropy.Source) (service: () → {Throw r, Fail, Clock, Entropy, Sql db} a):
    () → {Sql db} Result (Result a r) Text :=
  Sql.outcomeAt at (() => Entropy.given source service)

--| Two computations are equal.
def Sql.Stepping.Same [op: Type] [res: op → Type] (one other: Comp op res a): Prop := one = other

--| Two programs that go on alike from an operation are equal.
theorem Sql.Stepping.sameFrom ∀ [op: Type] [res: op → Type] (o: op)
    [one other: res o → Comp op res a]
    (same: ∀ (y: res o) => Sql.Stepping.Same (one y) (other y)):
    Sql.Stepping.Same (Call o one) (Call o other) :=
  Eq.cong (Call o) (Quot.funext _ _ _ _ same)

--| `service` as [`Sql.outcomeFrom`] runs it, after `asked` calls for bytes.
def Sql.Stepping.drawn (source: Entropy.Source) (asked: Nat) (service: () → {Throw r, Fail, Entropy, Sql db} a) ():
    {Throw r, Fail, Sql db} a :=
  Entropy.givenFrom source asked service

--| `service` as [`Sql.outcomeAtFrom`] runs it, after `asked` calls for bytes.
def Sql.Stepping.drawnAt (source: Entropy.Source) (asked: Nat)
    (service: () → {Throw r, Fail, Clock, Entropy, Sql db} a) ():
    {Throw r, Fail, Clock, Sql db} a :=
  Entropy.givenFrom source asked service

--| `service`, in the row of a handler that only uses the database.
def Sql.Stepping.untimed (service: () → {Throw r, Fail, Sql db} a) (): {Throw r, Fail, Sql db} a := service ()

--| `service`, in the row of a handler that may read the clock.
def Sql.Stepping.timed (service: () → {Throw r, Fail, Clock, Sql db} a) (): {Throw r, Fail, Clock, Sql db} a :=
  service ()

--| For the proof of [`Sql.piecesWithEntropy`]: where no bytes are asked for the
--| source makes no difference. Induction on the program, whose every operation
--| is handed on.
theorem Sql.Stepping.drawnSame ∀ (source: Entropy.Source) (asked: Nat) (service: () → {Throw r, Fail, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.Stepping.Same
      (Sql.Stepping.drawn source asked (() => service ()) ())
      (Sql.Stepping.untimed (() => service ()) ()) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))
    | Throw.raise _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnSame source asked (() => k y) (later y))

--| The same of a handler that may read the clock, for the proof of
--| [`Sql.piecesAtWithEntropy`].
theorem Sql.Stepping.drawnAtSame ∀ (source: Entropy.Source)
    (asked: Nat) (service: () → {Throw r, Fail, Clock, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.Stepping.Same
      (Sql.Stepping.drawnAt source asked (() => service ()) ())
      (Sql.Stepping.timed (() => service ()) ()) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Throw.raise _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later => Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnAtSame source asked (() => k y) (later y))

--| The same of a handler that doesn't read the clock, in a service where
--| another does, for the proof of [`Sql.piecesWithClockAndEntropy`].
theorem Sql.Stepping.drawnUntimedSame ∀ (source: Entropy.Source) (asked: Nat) (service: () → {Throw r, Fail, Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ())):
    Sql.Stepping.Same
      (Sql.Stepping.drawnAt source asked (() => service ()) ())
      (Sql.Stepping.timed (() => service ()) ()) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))
    | Throw.raise _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))
    | Sql.write _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))
    | Sql.add _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))
    | Sql.mark _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.sameFrom _ (y => Sql.Stepping.drawnUntimedSame source asked (() => k y) (later y))

--| A handler that asks for no random bytes does the same to the database, piece
--| by piece, and answers the same, whatever the source would have given.
theorem Sql.piecesWithEntropy ∀ (way: Sql.Way) (source: Entropy.Source)
    (service: () → {Throw r, Fail, Sql db} a) (start: db):
    Sql.pieces way (Sql.outcomeFrom source (() => service ())) start = Sql.pieces way (Sql.outcome service) start :=
  rewrite Sql.Stepping.drawnSame source 0 service
    (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))

--| [`Sql.piecesWithEntropy`] for a handler that reads the clock.
theorem Sql.piecesAtWithEntropy ∀ (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (service: () → {Throw r, Fail, Clock, Sql db} a) (start: db):
    Sql.pieces way (Sql.outcomeAtFrom now source (() => service ())) start
      = Sql.pieces way (Sql.outcomeAt now service) start :=
  rewrite Sql.Stepping.drawnAtSame source 0 service
    (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))

--| A handler that neither reads the clock nor asks for random bytes does the
--| same whatever the time and the source.
theorem Sql.piecesWithClockAndEntropy ∀ (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (service: () → {Throw r, Fail, Sql db} a) (start: db):
    Sql.pieces way (Sql.outcomeAtFrom now source (() => service ())) start
      = Sql.pieces way (Sql.outcome service) start :=
  rewrite Sql.Stepping.drawnUntimedSame source 0 service
        (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ()))) then
    Sql.piecesWithClock way now service start

--| What was proved of a handler that asks for no random bytes serves in a
--| service where another handler does. There every handler is run on a source,
--| [`Sql.outcomeFrom`], and for this one the source makes no difference:
--|
--|     Http.Route.onKeeps _ _ _ _ _
--|       (new => Sql.keepsWithEntropy (bookedKeeps shop way request new before))
--|       (error refused => before)
--|
--| where `bookedKeeps` says `Sql.keeps … (Sql.outcome (() => …))`.
theorem Sql.keepsWithEntropy ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [source: Entropy.Source]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcomeFrom source (() => service ())) :=
  rewrite Sql.piecesWithEntropy way source service start then kept

--| [`Sql.keepsWithEntropy`], of a promise about the answer as well.
theorem Sql.keepsAnsweringWithEntropy ∀ [rule: db → Prop] [holds: db → Result (Result a r) Text → Prop] [start: db]
    [way: Sql.Way] [source: Entropy.Source]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keepsAnswering rule holds start way (Sql.outcome service)):
    Sql.keepsAnswering rule holds start way (Sql.outcomeFrom source (() => service ())) :=
  rewrite Sql.piecesWithEntropy way source service start then kept

--| [`Sql.keepsWithEntropy`] for a handler that reads the clock: what was proved
--| of it with [`Sql.outcomeAt`] holds with [`Sql.outcomeAtFrom`].
theorem Sql.keepsAtWithEntropy ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant] [source: Entropy.Source]
    [service: () → {Throw r, Fail, Clock, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcomeAt now service)):
    Sql.keeps rule start way (Sql.outcomeAtFrom now source (() => service ())) :=
  rewrite Sql.piecesAtWithEntropy way now source service start then kept

--| [`Sql.keepsAtWithEntropy`], of a promise about the answer as well.
theorem Sql.keepsAnsweringAtWithEntropy ∀ [rule: db → Prop] [holds: db → Result (Result a r) Text → Prop] [start: db]
    [way: Sql.Way] [now: Instant] [source: Entropy.Source] [service: () → {Throw r, Fail, Clock, Sql db} a]
    (kept: Sql.keepsAnswering rule holds start way (Sql.outcomeAt now service)):
    Sql.keepsAnswering rule holds start way (Sql.outcomeAtFrom now source (() => service ())) :=
  rewrite Sql.piecesAtWithEntropy way now source service start then kept

--| [`Sql.keepsWithEntropy`] for a service that reads the clock too: what was
--| proved, with [`Sql.outcome`], of a handler that does neither holds with
--| [`Sql.outcomeAtFrom`].
theorem Sql.keepsWithClockAndEntropy ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [now: Instant]
    [source: Entropy.Source]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keeps rule start way (Sql.outcome service)):
    Sql.keeps rule start way (Sql.outcomeAtFrom now source (() => service ())) :=
  rewrite Sql.piecesWithClockAndEntropy way now source service start then kept

--| [`Sql.keepsWithClockAndEntropy`], of a promise about the answer as well.
theorem Sql.keepsAnsweringWithClockAndEntropy ∀ [rule: db → Prop] [holds: db → Result (Result a r) Text → Prop]
    [start: db] [way: Sql.Way] [now: Instant] [source: Entropy.Source]
    [service: () → {Throw r, Fail, Sql db} a] (kept: Sql.keepsAnswering rule holds start way (Sql.outcome service)):
    Sql.keepsAnswering rule holds start way (Sql.outcomeAtFrom now source (() => service ())) :=
  rewrite Sql.piecesWithClockAndEntropy way now source service start then kept
