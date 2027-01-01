--| Laws of computations whose proofs need function extensionality: the rest of
--| a `Call` is a function, and two of them are equal when they agree at every
--| result ([`Quot.funext`], so `Quot.sound` is the one axiom these use). The laws
--| that don't need it, [`Effect.foldCompDone`] and [`Effect.runPureBind`], are in
--| core/Effect.sw.
-- (docs/proposals/effect-polymorphism.md, "Proof tooling")

import Effect (
  Comp,
  foldComp,
  bind,
  bindAlways,
  Always,
  NoOp,
  NoRes,
  translate,
  noInject,
  noReply,
  runPure,
  SigMap,
  sigId,
  sigInject,
  sigReply
)
import Effect.Comp (Done, Call)
import Effect.SigMap (MkSigMap)
import Effect.Step (Asks, Over)

--| Sequencing with `Done` changes nothing. (`bind (Done x) next = next x` holds
--| by definition.)
theorem Effect.bindDone ∀ [op: Type] [res: op → Type] [a: Type]
    (computation: Comp op res a):
    bind computation Done = computation :=
  match computation with
    | Done x => byComputing
    | Call o rest =>
      let pointwise: ∀ (y: res o) => bind (rest y) Done = rest y := y => Effect.bindDone (rest y)
      let same := Quot.funext (res o) (y => Comp op res a) (y => bind (rest y) Done) rest pointwise
      Eq.cong (Call o) same

--| Sequencing computations is associative.
theorem Effect.bindAssoc ∀ [op: Type] [res: op → Type] [a b r: Type]
    (first: a → Comp op res b)
    (second: b → Comp op res r)
    (computation: Comp op res a):
    bind (bind computation first) second = bind computation (x => bind (first x) second) :=
  match computation with
    | Done x => byComputing
    | Call o rest =>
      let pointwise: ∀ (y: res o) => bind (bind (rest y) first) second = bind (rest y) (x => bind (first x) second) :=
        y => Effect.bindAssoc first second (rest y)
      let same :=
        Quot.funext
          (res o)
          (y => Comp op res r)
          (y => bind (bind (rest y) first) second)
          (y => bind (rest y) (x => bind (first x) second))
          pointwise
      Eq.cong (Call o) same

--| Handler fusion: folding a sequence folds its first part, with folding the
--| rest as what to do with each result.
theorem Effect.foldCompBind ∀ [op: Type] [res: op → Type] [a b r: Type] (done: b → r) (call: (o: op) → (res o → r) → r)
    (next: a → Comp op res b)
    (computation: Comp op res a):
    foldComp done call (bind computation next) = foldComp (x => foldComp done call (next x)) call computation :=
  match computation with
    | Done x => byComputing
    | Call o rest =>
      let pointwise: ∀ (y: res o) => foldComp done call (bind (rest y) next)
        = foldComp (x => foldComp done call (next x)) call (rest y) :=
        y => Effect.foldCompBind done call next (rest y)
      let same :=
        Quot.funext
          (res o)
          (y => r)
          (y => foldComp done call (bind (rest y) next))
          (y => foldComp (x => foldComp done call (next x)) call (rest y))
          pointwise
      Eq.cong (call o) same

--| A computation that performs nothing, moved into a row with abilities, is
--| its result.
-- A handler whose result is a function, run inside another ability, calls its
-- continuation this way, where the handler's own definition has `runPure`
-- (SW-1002, `Parse.labelWholeFrom`). Needs no extensionality: there are no
-- operations to map.
@[moved.pure]
theorem Effect.translateNoOp ∀ [op: Type] [res: op → Type] [a: Type] (computation: Comp NoOp NoRes a):
    translate (MkSigMap noInject noReply: SigMap NoOp NoRes op res) computation = Done (runPure computation) :=
  match computation with
    | Done x => byComputing
    | Call () rest

--| Sequencing that hands on a fact is sequencing, when the rest doesn't use
--| the fact: `bindAlways` runs as `bind` does.
theorem Effect.bindAlwaysBind ∀ [op: Type] [res: op → Type] [a b: Type] [property: a → Prop]
    (next: a → Comp op res b)
    (computation: Comp op res a)
    (holds: Always property computation):
    bindAlways computation holds (x _ => next x) = bind computation next :=
  match computation with
    | Done x => byComputing
    | Call o rest =>
      let pointwise: ∀ (y: res o) => bindAlways (rest y) (holds y) (x _ => next x) = bind (rest y) next := y =>
        Effect.bindAlwaysBind next (rest y) (holds y)
      let same :=
        Quot.funext
          (res o)
          (y => Comp op res b)
          (y => bindAlways (rest y) (holds y) (x _ => next x))
          (y => bind (rest y) next)
          pointwise
      Eq.cong (Call o) same

--| Moving a sequence into another row is moving its two parts. By computing it is
--| so only for a first part that is known.
theorem Effect.translateBind ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    (moving: SigMap op1 res1 op2 res2)
    (next: a → Comp op1 res1 b)
    (computation: Comp op1 res1 a):
    translate moving (bind computation next) = bind (translate moving computation) (x => translate moving (next x)) :=
  match computation with
    | Done x => byComputing
    | Call o rest => Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Effect.translateBind moving next (rest _)))

--| Moving a computation along the mapping that changes nothing changes nothing.
theorem Effect.translateId ∀ [op: Type] [res: op → Type] [a: Type]
    (computation: Comp op res a):
    translate sigId computation = computation :=
  match computation with
    | Done x => byComputing
    | Call o rest => Eq.cong (Call o) (Quot.funext _ _ _ _ (y => Effect.translateId (rest y)))

--| Where a program is when a handler meets it: `Over`, with its result, or
--| `Asks`, at an operation, with what comes after each answer. For
--| [`Effect.HandsOn`], which speaks of a handler one step at a time.
-- `o` is an operation of the program's own row, `op1`, and `rest` is already in
-- the handler's, `op2`. A type of its own, not a `Comp op1 res1 a`: `cases`
-- takes this apart once, and what is left of the program stays whole.
type Effect.Step (op1: Type) (res1: op1 → Type) (op2: Type) (res2: op2 → Type) (a: Type): Type =
  | Over (x: a)
  | Asks (o: op1) (rest: res1 o → Comp op2 res2 a)

--| At this step of a program the handler `run` does nothing of its own: it gives
--| a result as it is, and hands an operation on, then runs the rest.
--|
--| `from` moves the program into the row `run` handles, and `into` into the row
--| `run` leaves. For a handler written out, `cases` proves this of every step:
--| see [`Effect.passes`].
def Effect.HandsOn [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [op3: Type]
    [res3: op3 → Type] [a: Type]
    (run: (() → Comp op2 res2 a) → () → Comp op3 res3 a)
    (from: SigMap op1 res1 op2 res2)
    (into: SigMap op1 res1 op3 res3):
    (step: Effect.Step op1 res1 op2 res2 a) → Prop
  | Over x => run (() => Done x) () = Done x
  | Asks o rest =>
    run (() => Call (sigInject from o) (y => rest (sigReply from o y))) ()
      = Call (sigInject into o) (y => run (() => rest (sigReply into o y)) ())

--| [`Effect.passes`] where the statement's row has more in it than the program
--| performs: running the program under the handler is moving it into that row.
--| Both sides then need their row written, so the right one is a `def` too:
--|
--|     import Std (Clock, Effect, Entropy, Fail)
--|
--|     def drawn (source: Entropy.Source) (service: () → {Clock, Entropy, Fail} a) (): {Clock, Fail} a :=
--|       Entropy.given source service
--|
--|     def timed (service: () → {Clock, Fail} a) (): {Clock, Fail} a := service ()
--|
--|     theorem drawnSame ∀ (source: Entropy.Source) (service: () → {Fail} a):
--|         drawn source (() => service ()) () = timed (() => service ()) () :=
--|       Effect.passesInto (drawn source) cases
theorem Effect.passesInto ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [op3: Type]
    [res3: op3 → Type] [a: Type]
    [from: SigMap op1 res1 op2 res2]
    [into: SigMap op1 res1 op3 res3]
    [computation: Comp op1 res1 a]
    (run: (() → Comp op2 res2 a) → () → Comp op3 res3 a)
    (each: ∀ (step: Effect.Step op1 res1 op2 res2 a) => Effect.HandsOn run from into step):
    run (() => translate from computation) () = translate into computation :=
  match computation with
    | Done x => each (Over x)
    | Call o rest =>
      rewrite each (Asks o (y => translate from (rest y))) then
        Eq.cong (Call _) (Quot.funext _ _ _ _ (y => Effect.passesInto [computation := rest _] run each))

--| A handler does nothing to a program that performs none of what it handles,
--| if it hands every other operation on. So what was proved of the program
--| alone holds of it under the handler:
--|
--|     import Std (Clock, Effect, Entropy, Fail, Instant)
--|
--|     --| A handler of a service that reads the clock and asks for random bytes,
--|     --| at a time and on a source of bytes.
--|     def ran (now: Instant) (source: Entropy.Source) (service: () → {Clock, Entropy, Fail} a) (): {Fail} a :=
--|       Clock.fixed now (() => Entropy.given source service)
--|
--|     --| One that does neither is run as it is.
--|     theorem unused ∀ (now: Instant) (source: Entropy.Source) (service: () → {Fail} a):
--|         ran now source (() => service ()) () = service () :=
--|       Effect.passes (ran now source) cases
--|
--| `cases` goes through the program's operations and sees by computing that
--| `ran` hands each of them on. Two things to write as above: the handler as a
--| `def` with its rows and the last `()`, and the equation as a theorem of its
--| own, to `rewrite` with where it is needed. Inside a larger proof the rows
--| may not be known yet, and `cases` then runs out of steps.
--|
--| It isn't for a handler that keeps a count of the operations it hands on, or
--| answers one of them itself. Where the statement's row has more in it than
--| the program performs there is [`Effect.passesInto`].
theorem Effect.passes ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a: Type]
    [from: SigMap op1 res1 op2 res2]
    [computation: Comp op1 res1 a]
    (run: (() → Comp op2 res2 a) → () → Comp op1 res1 a)
    (each: ∀ (step: Effect.Step op1 res1 op2 res2 a) => Effect.HandsOn run from sigId step):
    run (() => translate from computation) () = computation :=
  Eq.trans (Effect.passesInto run each) (Effect.translateId computation)

--| [`Effect.passes`] where more follows: a handler hands on all that a first
--| part does, if it handles none of it, and then runs the rest. `cases` proves
--| `each`, as there, and here too the equation is best a theorem of its own,
--| with its rows written out.
theorem Effect.passesFirst ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type] [a b: Type]
    [from: SigMap op1 res1 op2 res2]
    [computation: Comp op1 res1 b]
    [next: b → Comp op2 res2 a]
    (run: (() → Comp op2 res2 a) → () → Comp op1 res1 a)
    (each: ∀ (step: Effect.Step op1 res1 op2 res2 a) => Effect.HandsOn run from sigId step):
    run (() => bind (translate from computation) next) () = bind computation (x => run (() => next x) ()) :=
  match computation with
    | Done x => byComputing
    | Call o rest =>
      rewrite each (Asks o (y => bind (translate from (rest y)) next)) then
        Eq.cong (Call o) (Quot.funext _ _ _ _ (y => Effect.passesFirst [computation := rest y] run each))
