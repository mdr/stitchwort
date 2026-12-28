-- Handlers that loop over what they read, for `Sql.keeps`: a program each of
-- whose operations keeps the rule, whatever state it finds, keeps it. A file
-- of its own, so that only the proofs that use it load it.
namespace Sql
-- The last five for the compiler, which moves a loop by them (`Effect/Moved.sw`).
import Effect (
  Effects,
  AlwaysIn,
  CompIn,
  translateMap,
  translateForEach,
  translateFilterMap,
  translateFlatMap,
  translateFoldLeft
)
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known, Broken)
import Sql.Mark (Begin, Commit, TakeBack, Spoil, Unmeant)

--| What `next` makes of the value `first` comes to.
def Sql.Stepping.after (first: () → b) (next: b → c): c := next (first ())

--| `holds` comes to a proposition that is true, whatever the other abilities
--| it uses answer.
def Sql.Stepping.Always [e: Effects] (holds: () → {e} Prop): Prop :=
  Sql.Stepping.after [b := CompIn e Prop] holds (AlwaysIn (it => it) e)

--| What is asked of an operation: `well`, of its going well, and if failures
--| are followed, `failed` too, whatever reason the program is given: a text,
--| or a transaction's [`Sql.Fault`].
def Sql.Stepping.asked (failing: Bool) (well: Prop) (failed: reason → Prop): Prop :=
  if failing then well ∧ ∀ (why: reason) => failed why else well

--| Both proofs, of which the second is used only if failures are followed.
theorem Sql.Stepping.asks ∀ (failing: Bool) [well: Prop] [failed: reason → Prop]
    (proof: well) (proofFailed: ∀ (why: reason) => failed why):
    Sql.Stepping.asked failing well failed :=
  match failing with
    | True => (proof, proofFailed)
    | False => proof

--| What is asked of an operation, from what was asked of it in a shorter
--| program.
theorem Sql.Stepping.asksOf ∀ (failing: Bool) [well was: Prop] [failed wasFailed: reason → Prop]
    (first: Sql.Stepping.asked failing was wasFailed)
    (on: was → well) (onFailed: ∀ (why: reason) => wasFailed why → failed why):
    Sql.Stepping.asked failing well failed :=
  match failing with
    | True => (on first.left, why => onFailed why (first.right why))
    | False => on first

--| Whether what `prog` does to the database keeps `rule` step by step: each
--| write and each add, done to any state that keeps the rule, leaves one that
--| does. A read, whatever it answers, changes nothing, so it asks nothing. The
--| program is followed with every answer it could get, from the database at
--| each step any state that keeps the rule, not the one the step before left:
--| the state may be other requests' work. If `failing`, it is followed from
--| every operation that fails as well. Of a program that sends text with no
--| meaning it can't be proved ([`Sql.NeedsMeaning`]).
def Sql.Stepping.steps [e: Effects] (failing: Bool) (rule: db → Prop) (prog: () → {Sql db | e} a): {e} Prop :=
  handle prog() with
    | return _ => True
    | Sql.ask _, resume =>
      Sql.Stepping.asked failing
        (∀ (now: db) (way: Sql.Way) => rule now → Sql.Stepping.Always (() => resume (Known now way)))
        (why => Sql.Stepping.Always (() => resume (Broken why)))
    | Sql.write write, resume =>
      Sql.Stepping.asked failing
        (∀ (now: db) => rule now
          → (match write.apply now with
            | Ok after => rule after ∧ Sql.Stepping.Always (() => resume (Ok (Ok ())))
            | Err clash => Sql.Stepping.Always (() => resume (Ok (Err clash)))))
        (why => Sql.Stepping.Always (() => resume (Err why)))
    | Sql.add add, resume =>
      Sql.Stepping.asked failing
        (∀ (now: db) (way: Sql.Way) => rule now
          → (match add.onModel way now with
            | Ok saved => rule saved.snd ∧ Sql.Stepping.Always (() => resume (Ok (Ok saved.fst)))
            | Err clash => Sql.Stepping.Always (() => resume (Ok (Err clash)))))
        (why => Sql.Stepping.Always (() => resume (Err why)))
    | Sql.mark mark, resume =>
      match mark with
        | Unmeant text => Sql.NeedsMeaning text
        | Begin _ => Sql.Stepping.asked failing (Sql.Stepping.Always (() => resume (Ok ()))) (why =>
          Sql.Stepping.Always (() => resume (Err why)))
        | _ => Sql.Stepping.Always (() => resume (Ok ()))

--| [`Sql.Steps`] and [`Sql.StepsThroughFailures`], as `failing` says. The laws
--| are of this, so that each serves for both.
def Sql.Stepping.Steps [e: Effects] (failing: Bool) (rule: db → Prop) (prog: () → {Sql db, Fail, Throw r | e} a):
    Prop :=
  Sql.Stepping.Always (() => Sql.Stepping.steps failing rule prog)

--| [`Sql.StepsWithClock`] and [`Sql.StepsWithClockThroughFailures`], as
--| `failing` says.
def Sql.Stepping.StepsWithClock [e: Effects] (failing: Bool)
    (rule: db → Prop) (prog: () → {Sql db, Fail, Clock, Throw r | e} a):
    Prop :=
  Sql.Stepping.Always (() => Sql.Stepping.steps failing rule prog)

--| Every step of `prog` keeps `rule`: a way to prove [`Sql.keeps`] of a
--| program that loops, or reads much and writes little. The program may use
--| the database, `Fail` and one `Throw`, as the body of a transaction does;
--| [`Sql.StepsWithClock`] is the same for one that reads the clock too.
--|
--| Whatever only reads keeps every rule this way, and [`Sql.OnlyReads`] has the
--| line that proves it: `cases` follows the reads and the branches. By hand,
--| the proof goes on from step to step, to `byComputing` at the program's end.
--| A read and an add take `now way kept => …`: the state found, what the
--| database chose (an order of rows, a new number), and that the rule holds.
--| Any other write leaves nothing to choose, and takes `now kept => …`.
--| Reading the clock, in a [`Sql.StepsWithClock`], takes the time alone.
--| [`Sql.Steps.flatMap`],
--| [`Sql.Steps.map`], [`Sql.Steps.filterMap`], [`Sql.Steps.forEach`] and
--| [`Sql.Steps.foldLeft`] take a loop at one go, asking the same of what it
--| does with one element, `flatMapThen` and its like are for a loop the
--| program goes on from, and [`Sql.Steps.bind`] takes any
--| part of a program whose answer the rest uses.
--|
--| It asks more than `Sql.keeps` does: each write must keep the rule on its
--| own, from any state that keeps it. So a program that keeps the rule
--| because of what it read before it wrote, in one transaction, isn't
--| proved this way, though it may keep it; nor is one that breaks the rule
--| inside a transaction and mends it before the end. For such a transaction,
--| with more to do after it, there is [`Sql.keepsThenSteps`], and
--| [`Sql.keepsThenCalling`] if what is done after it calls another service.
--| `e` is nothing: it lets the program's abilities be named here.
--|
--| A program whose type has no `Throw` is moved to a type that has one, and
--| the laws about loops fit no program that was moved. Give its type a `Throw r`,
--| or write it as `Throw.never (() => …)` and prove it with [`Sql.Steps.never`].
@[
  auto.help "`Sql.Steps` is for a program that uses the database, `Fail` and `Throw`, and its laws fit no other: for one that reads the clock as well, state the theorem with `Sql.StepsWithClock rule (() => …)`, which is proved the same way, and for one that calls another service with `Sql.StepsCalling rule (() => …)`"
]
def Sql.Steps [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Throw r | e} a): Prop :=
  Sql.Stepping.Steps [e := e] False rule prog

--| [`Sql.Steps`] of a program whose database may fail it, for
--| [`Sql.keepsThroughFailures`]: for a loop that catches a `Fail` and goes on
--| to use the database. Every operation asks for a pair: the proof it has for
--| `Sql.Steps`, and `why => …` for what the program does if it fails. Where the
--| `Fail` ends the program that is `why => .impossible`.
--|
--| The laws are those of `Sql.Steps`, by the same names: `Sql.Steps.flatMap`
--| proves either. In a transaction too the body's operations are followed from
--| their failures. That asks more than is needed there, since nothing of a
--| transaction with a failure in it is saved.
@[
  auto.help "`Sql.StepsThroughFailures` is for a program that uses the database, `Fail` and `Throw`, and its laws fit no other: for one that reads the clock as well, state the theorem with `Sql.StepsWithClockThroughFailures rule (() => …)`, which is proved the same way"
]
def Sql.StepsThroughFailures [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Throw r | e} a): Prop :=
  Sql.Stepping.Steps [e := e] True rule prog

--| [`Sql.Steps`] for a program that may read the clock as well. Its laws have
--| the same names, and [`Sql.StepsWithClock.transaction`] goes from one to the
--| other.
@[
  auto.help "`Sql.StepsWithClock` is for a program that uses the database, the clock, `Fail` and `Throw`, and its laws fit no other: for one that calls another service, state the theorem with `Sql.StepsCalling rule (() => …)`"
]
def Sql.StepsWithClock [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Clock, Throw r | e} a): Prop :=
  Sql.Stepping.StepsWithClock [e := e] False rule prog

--| [`Sql.StepsThroughFailures`] for a program that may read the clock as well.
--| Its laws are those of [`Sql.StepsWithClock`].
def Sql.StepsWithClockThroughFailures [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Clock, Throw r | e} a):
    Prop :=
  Sql.Stepping.StepsWithClock [e := e] True rule prog

--| The rule holds in a piece: of the state now, and of each state an open
--| transaction may go back to.
def Sql.World.Ruled (world: Sql.World db) (rule: db → Prop): Prop :=
  rule world.now ∧ ∀ (state ∈ world.kept) => rule state

--| An operation keeps the rule in a piece that has room for it or not: when
--| the piece has already used the database outside a transaction it ends
--| here, and the operation begins the next one, from any state that keeps the
--| rule.
theorem Sql.Pieces.World.nextKeeps ∀ (inside: Sql.Pieces.World db) (step: Sql.Pieces.World db → Sql.Pieces db a)
    (rule: db → Prop) (ends: db → a → Prop) (ruled: inside.world.Ruled rule)
    (on: ∀ (inside: Sql.Pieces.World db) => inside.world.Ruled rule → (step inside).Keeps rule ends):
    (inside.next step).Keeps rule ends :=
  match inside with
    | { world = { now, kept = [], way }, used = True } => (
      ruled.left,
      (later isRuled =>
        on { world = { now = later, kept = [], way }, used = True } (isRuled, state none => Void.impossible none))
    )
    | { world = { now, kept = [], way }, used = False } => on { world = { now, kept = [], way }, used = True } ruled
    | { world = { now, kept = [first, ..rest], way }, used = True } =>
      on { world = { now, kept = [first, ..rest], way }, used = True } ruled
    | { world = { now, kept = [first, ..rest], way }, used = False } =>
      on { world = { now, kept = [first, ..rest], way }, used = True } ruled

--| The edges of a transaction leave the rule holding: they only move among
--| states that keep it.
theorem Sql.World.markedRuled ∀ (world: Sql.World db) (mark: Sql.Mark) (rule: db → Prop) (ruled: world.Ruled rule):
    (world.marked mark).Ruled rule :=
  match mark with
    | Begin _ => (
      ruled.left,
      (state member =>
        match member with
          | Inl isNow => rewrite <- isNow then ruled.left
          | Inr old => ruled.right state old)
    )
    | Commit _ => (ruled.left, (state member => ruled.right state (List.memDrop _ _ _ member)))
    | TakeBack _ =>
      match world with
        | { now, kept = [], way } => ruled
        | { now, kept = [first, ..rest], way } =>
          (ruled.right first (Inl byComputing), (state member => ruled.right state (Inr member)))
    | Spoil _ => ruled
    | Unmeant _ => ruled

--| For the proof of [`Sql.Stepping.keeps`]: the same from the middle of a
--| piece. Proof idea: induction on the program. Each operation is done to
--| the state the piece has, which keeps the rule, and so is one of those the
--| program's steps were followed from.
theorem Sql.Stepping.keepsFrom ∀ (rule: db → Prop) (prog: () → {Sql db} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (inside: Sql.Pieces.World db) (ruled: inside.world.Ruled rule)
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps False rule prog)):
    (Sql.piecesFrom prog inside).Keeps rule (left _ => rule left) :=
  match reify prog with
    | return x => ruled.left
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => inside.nextKeeps _ rule _ ruled (on isRuled =>
          Sql.Stepping.keepsFrom rule
            (() => k (Known on.world.now on.world.way))
            (later _)
            { on | world = { on.world | way = on.world.way.asked } }
            isRuled
            (steps on.world.now on.world.way isRuled.left))
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => inside.nextKeeps _ rule _ ruled (on isRuled =>
          let was := steps on.world.now isRuled.left
          match write.apply on.world.now with
            | Ok after =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok (Ok ())))
                (later _)
                { on | world = { on.world | now = after } }
                (was.left, isRuled.right)
                was.right
            | Err clash => Sql.Stepping.keepsFrom rule (() => k (Ok (Err clash))) (later _) on isRuled was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => inside.nextKeeps _ rule _ ruled (on isRuled =>
          let was := steps on.world.now on.world.way isRuled.left
          match add.onModel on.world.way on.world.now with
            | Ok (key, after) =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok (Ok key)))
                (later _)
                { on | world = { on.world | now = after, way = on.world.way.next } }
                (was.left, isRuled.right)
                was.right
            | Err clash =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok (Err clash)))
                (later _)
                { on | world = { on.world | way = on.world.way.next } }
                isRuled
                was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Begin closed => inside.nextKeeps _ rule _ ruled (on isRuled =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok ()))
                (later _)
                { on | world = on.world.marked (Begin closed) }
                (on.world.markedRuled (Begin closed) rule isRuled)
                steps)
            | Commit closed =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok ()))
                (later _)
                { inside | world = inside.world.marked (Commit closed) }
                (inside.world.markedRuled (Commit closed) rule ruled)
                steps
            | TakeBack closed =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok ()))
                (later _)
                { inside | world = inside.world.marked (TakeBack closed) }
                (inside.world.markedRuled (TakeBack closed) rule ruled)
                steps
            | Spoil why =>
              Sql.Stepping.keepsFrom rule
                (() => k (Ok ()))
                (later _)
                { inside | world = inside.world.marked (Spoil why) }
                (inside.world.markedRuled (Spoil why) rule ruled)
                steps

--| A program each of whose steps keeps the rule keeps it.
theorem Sql.Stepping.keeps ∀ (rule: db → Prop) (start: db) (way: Sql.Way) (prog: () → {Sql db} a)
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps False rule prog)) (before: rule start):
    Sql.keeps rule start way prog :=
  Sql.Stepping.keepsFrom rule prog
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    { world = { now = start, kept = [], way }, used = False }
    (before, (state none => Void.impossible none))
    steps

--| The write keeps the rule: whatever state it is saved in, if the rule held
--| there it holds after. It says nothing of a write that is refused, which
--| changes nothing. [`Sql.Write.Keeps.step`] uses it in a proof about a program.
--|
--| Write a service's facts about its writes this way, for any rule, and prove
--| the service from them once, whatever the rule
--| (`settles: ∀ (order: Nat) => (settle order).Keeps rule`).
def Sql.Write.Keeps (write: Sql.Write db) (rule: db → Prop): Prop :=
  ∀ (now after: db) => rule now → write.apply now = Ok after → rule after

--| [`Sql.Write.Keeps`] of an add, whichever number the database gives.
def Sql.Add.Keeps (add: Sql.Add db) (rule: db → Prop): Prop :=
  ∀ (now after: db) (key: Nat) => rule now → add.Allows now (Ok (key, after)) → rule after

--| At a write in a proof of [`Sql.Steps`], or of any of its kind: the write
--| keeps the rule, and what is left is what the program does next, `saved` when
--| the write was saved and `refused` when it clashed. Without it these are the
--| two arms of a `match` on `write.apply now`.
--|
--| Where the program does nothing more with the database, `saved` is
--| `byComputing`, and `refused` too, or `_ => .impossible` if the program then
--| fails or refuses. `cases then (now kept => …)` goes to each write by itself:
--|
--|     import Std (Fail, List, Nat, Option, Sql, Throw)
--|
--|     @[sql]
--|     type Job = { id: Nat, pence: Nat }
--|
--|     type Shop = { jobs: List Job }
--|
--|     def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
--|
--|     def reprice (id pence: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .pence pence] .id (Sql.is id)
--|
--|     --| Adds a pound to a job's price, if it is there.
--|     def dearer (id: Nat): {Sql Shop, Fail, Throw r} () := Sql.transaction (() =>
--|       match (Jobs.table.all |> .whereIs .id id).first.fetch with
--|         | None => ()
--|         | Some job =>
--|           match (reprice id (job.pence + 100)).save with
--|             | Ok _ => ()
--|             | Err _ => Fail.fail "not saved")
--|
--|     theorem dearerSteps ∀ [r: Type] (rule: Shop → Prop)
--|         (reprices: ∀ (id pence: Nat) => (reprice id pence).Keeps rule) (id: Nat):
--|         Sql.Steps [r := r] rule (() => dearer id) :=
--|       Sql.Steps.transaction
--|         (cases then (now kept => (reprices _ _).step kept (saved := byComputing) (refused := _ => .impossible)))
--|
--| If a `_` can't be worked out, name what the program writes there.
theorem Sql.Write.Keeps.step ∀ [write: Sql.Write db] [rule: db → Prop] [now: db] [goesOn: Prop]
    [clashes: Sql.Clash → Prop] (keeps: write.Keeps rule) (kept: rule now)
    (saved: goesOn) (refused: ∀ (clash: Sql.Clash) => clashes clash):
    (match write.apply now with
      | Ok after => rule after ∧ goesOn
      | Err clash => clashes clash) :=
  match done: write.apply now with
    | Ok after => (keeps now after kept done, saved)
    | Err clash => refused clash

--| [`Sql.Write.Keeps.step`] at an add, in a proof that has come to it with
--| `now way kept => …`. `saved` is given the number that the database made.
theorem Sql.Add.Keeps.step ∀ [add: Sql.Add db] [rule: db → Prop] [now: db] [way: Sql.Way] [goesOn: Nat → Prop]
    [clashes: Sql.Clash → Prop] (keeps: add.Keeps rule) (kept: rule now)
    (saved: ∀ (key: Nat) => goesOn key) (refused: ∀ (clash: Sql.Clash) => clashes clash):
    (match add.onModel way now with
      | Ok done => rule done.snd ∧ goesOn done.fst
      | Err clash => clashes clash) :=
  match ran: add.onModel way now with
    | Ok (key, after) => (keeps now after key kept (Sql.Add.onModelSaved add way now after key ran), saved key)
    | Err clash => refused clash

--| At a test, whatever it comes to: each branch keeps the rule by itself. For a
--| handler that begins with `if !(signed request) then Http.refuse …`, it is
--| `Sql.Steps.ifElse .impossible …`, and the proof never looks into `signed`,
--| which `cases` would, and could spend minutes there. When the rest needs to
--| know what the test said, use `match` instead.
theorem Sql.Steps.ifElse ∀ [failing: Bool] [rule: db → Prop] [asked: Bool] [yes no: () → {Sql db, Fail, Throw r} a]
    (whenTrue: Sql.Stepping.Steps failing rule yes)
    (whenFalse: Sql.Stepping.Steps failing rule no):
    Sql.Stepping.Steps failing rule (() => if asked then yes () else no ()) :=
  match asked with
    | True => whenTrue
    | False => whenFalse

--| For the proof of [`Sql.Steps.bind`]: induction on the first part, whose steps
--| are the whole program's until it ends.
theorem Sql.Steps.bindFrom ∀ (failing: Bool) (rule: db → Prop)
    (first: () → {Sql db, Fail, Throw r} a) (next: a → {Sql db, Fail, Throw r} b)
    (tree: Effect.AlwaysTree (x => Unit) (first ()))
    (steps: Sql.Stepping.Steps failing rule first)
    (after: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => next x)):
    Sql.Stepping.Steps failing rule (() => next (first ())) :=
  match reify first with
    | return x => after x
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now way kept =>
              Sql.Steps.bindFrom failing rule
                (() => k (Known now way))
                next
                (later (Known now way))
                (steps now way kept)
                after)
            (why was => Sql.Steps.bindFrom failing rule (() => k (Broken why)) next (later (Broken why)) was after)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now kept =>
              let was := steps now kept
              match write.apply now with
                | Ok _ => (
                  was.left,
                  Sql.Steps.bindFrom failing rule (() => k (Ok (Ok ()))) next (later (Ok (Ok ()))) was.right after
                )
                | Err clash =>
                  Sql.Steps.bindFrom failing rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after)
            (why was => Sql.Steps.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now way kept =>
              let was := steps now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.Steps.bindFrom failing rule (() => k (Ok (Ok key))) next (later (Ok (Ok key))) was.right after
                )
                | Err clash =>
                  Sql.Steps.bindFrom failing rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after)
            (why was => Sql.Steps.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => steps
            | Begin _ =>
              Sql.Stepping.asksOf failing steps
                (steps => Sql.Steps.bindFrom failing rule (() => k (Ok ())) next (later (Ok ())) steps after)
                (why was => Sql.Steps.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
            | _ => Sql.Steps.bindFrom failing rule (() => k (Ok ())) next (later (Ok ())) steps after

--| A program whose first part keeps the rule step by step, and whose rest
--| does whatever the first part comes to, does so as a whole. For the rest the
--| first part's answer is any value: when more has to be known of it, follow
--| the steps instead.
theorem Sql.Steps.bind ∀ [failing: Bool] [rule: db → Prop]
    [first: () → {Sql db, Fail, Throw r} a] [next: a → {Sql db, Fail, Throw r} b]
    (steps: Sql.Stepping.Steps failing rule first)
    (after: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => next x)):
    Sql.Stepping.Steps failing rule (() => next (first ())) :=
  Sql.Steps.bindFrom failing rule first next
    (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
    steps
    after

--| A program keeps the rule whatever is made of its answer, such as the
--| response that a route writes from what its handler gives
--| ([`Http.Route.serving`]).
theorem Sql.Steps.mapAnswer ∀ [failing: Bool] [rule: db → Prop] [prog: () → {Sql db, Fail, Throw r} a] [f: a → b]
    (steps: Sql.Stepping.Steps failing rule prog):
    Sql.Stepping.Steps failing rule (() => f (prog ())) :=
  Sql.Steps.bind [next := x => f x] steps (_ => byComputing)

--| A program that is a `flatMap` whose function uses the database: each step
--| keeps the rule if each step of the function does, for any element. For a
--| loop of reads that is one word, `Sql.Steps.flatMap (x now way kept => byComputing)`.
theorem Sql.Steps.flatMap ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} List b]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x)):
    Sql.Stepping.Steps failing rule (() => xs.flatMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.Steps.bind [first := () => f x] [next := y => y ++ rest.flatMap f] (each x) (y =>
      Sql.Steps.bind [first := () => rest.flatMap f] [next := all => y ++ all] (Sql.Steps.flatMap [f := f] each) (all =>
        byComputing))

--| [`Sql.Steps.flatMap`] and what the program does next with the list, `after`,
--| whatever is in it: `Sql.Steps.flatMapThen (x now way kept => byComputing) (all => byComputing)`
--| for a loop of reads whose list is then answered.
theorem Sql.Steps.flatMapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} List b] [next: List b → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.Steps failing rule (() => next all)):
    Sql.Stepping.Steps failing rule (() => next (xs.flatMap f)) :=
  Sql.Steps.bind [first := () => xs.flatMap f] (Sql.Steps.flatMap [f := f] each) after

--| A program that is a `map` whose function uses the database: each step
--| keeps the rule if each step of the function does, for any element. For a
--| loop of reads that is one word, `Sql.Steps.map (x now way kept => byComputing)`.
theorem Sql.Steps.map ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} b]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x)):
    Sql.Stepping.Steps failing rule (() => xs.map f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.Steps.bind [first := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.Steps.bind [first := () => rest.map f] [next := all => [y, ..all]] (Sql.Steps.map [f := f] each) (all =>
        byComputing))

--| [`Sql.Steps.map`] and what the program does next with the list, `after`,
--| whatever is in it: `Sql.Steps.mapThen (x now way kept => byComputing) (all => byComputing)`
--| for a loop of reads whose list is then answered.
theorem Sql.Steps.mapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} b] [next: List b → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.Steps failing rule (() => next all)):
    Sql.Stepping.Steps failing rule (() => next (xs.map f)) :=
  Sql.Steps.bind [first := () => xs.map f] (Sql.Steps.map [f := f] each) after

--| A program that is a `forEach`. A loop that writes keeps the rule when what
--| it does with any one element does, from any state that keeps it.
--|
--| The loop may be given its function by name, `jobs.forEach note`, also where that
--| performs less than the program, `{Sql db, Fail}` say. The loop then has the
--| smaller row itself and is moved as a whole, which the compiler undoes where the
--| law wouldn't fit. The same goes for the other loops here.
theorem Sql.Steps.forEach ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} ()]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x)):
    Sql.Stepping.Steps failing rule (() => xs.forEach f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.Steps.bind [first := () => f x] [next := _ => rest.forEach f] (each x) (_ => Sql.Steps.forEach [f := f] each)

--| [`Sql.Steps.forEach`] and what the program does next.
theorem Sql.Steps.forEachThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} ()] [next: () → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x))
    (after: Sql.Stepping.Steps failing rule (() => next ())):
    Sql.Stepping.Steps failing rule (() => next (xs.forEach f)) :=
  Sql.Steps.bind [first := () => xs.forEach f] (Sql.Steps.forEach [f := f] each) (match | () => after)

--| A program that is a `filterMap` whose function uses the database: each step
--| keeps the rule if each step of the function does, for any element.
theorem Sql.Steps.filterMap ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} Option b]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x)):
    Sql.Stepping.Steps failing rule (() => xs.filterMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.Steps.bind [first := () => f x] [next := y => List.consSome y (rest.filterMap f)] (each x) (y =>
        Sql.Steps.bind
          [first := () => rest.filterMap f]
          [next := all => List.consSome y all]
          (Sql.Steps.filterMap [f := f] each)
          (all => byComputing))

--| [`Sql.Steps.filterMap`] and what the program does next with the list,
--| `after`, whatever is in it.
theorem Sql.Steps.filterMapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} Option b] [next: List b → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.Steps failing rule (() => next all)):
    Sql.Stepping.Steps failing rule (() => next (xs.filterMap f)) :=
  Sql.Steps.bind [first := () => xs.filterMap f] (Sql.Steps.filterMap [f := f] each) after

--| A program that is a `foldLeft` whose function uses the database, as a loop
--| that carries a total is: each step keeps the rule if each step of the
--| function does, for any element and whatever the total is by then. For a loop
--| of reads that is `Sql.Steps.foldLeft (total x now way kept => byComputing)`.
theorem Sql.Steps.foldLeft ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [initial: b] [f: b → a → {Sql db, Fail, Throw r} b]
    (each: ∀ (total: b) (x: a) => Sql.Stepping.Steps failing rule (() => f total x)):
    Sql.Stepping.Steps failing rule (() => xs.foldLeft initial f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.Steps.bind [first := () => f initial x] [next := total => rest.foldLeft total f] (each initial x) (total =>
        Sql.Steps.foldLeft [f := f] each)

--| [`Sql.Steps.foldLeft`] and what the program does next with what the loop
--| came to, `after`, whatever it is.
theorem Sql.Steps.foldLeftThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [initial: b]
    [f: b → a → {Sql db, Fail, Throw r} b] [next: b → {Sql db, Fail, Throw r} c]
    (each: ∀ (total: b) (x: a) => Sql.Stepping.Steps failing rule (() => f total x))
    (after: ∀ (total: b) => Sql.Stepping.Steps failing rule (() => next total)):
    Sql.Stepping.Steps failing rule (() => next (xs.foldLeft initial f)) :=
  Sql.Steps.bind [first := () => xs.foldLeft initial f] (Sql.Steps.foldLeft [f := f] each) after

--| For the proof of [`Sql.StepsWithClock.bind`]: induction on the first part, whose steps
--| are the whole program's until it ends.
theorem Sql.StepsWithClock.bindFrom ∀ (failing: Bool) (rule: db → Prop)
    (first: () → {Sql db, Fail, Clock, Throw r} a) (next: a → {Sql db, Fail, Clock, Throw r} b)
    (tree: Effect.AlwaysTree (x => Unit) (first ()))
    (steps: Sql.Stepping.StepsWithClock failing rule first)
    (after: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => next x)):
    Sql.Stepping.StepsWithClock failing rule (() => next (first ())) :=
  match reify first with
    | return x => after x
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => time =>
          Sql.StepsWithClock.bindFrom failing rule (() => k time) next (later time) (steps time) after
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => soFar =>
          Sql.StepsWithClock.bindFrom failing rule (() => k soFar) next (later soFar) (steps soFar) after
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later =>
          match
            | () => Sql.StepsWithClock.bindFrom failing rule (() => k ()) next (later ()) (steps ()) after
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now way kept =>
              Sql.StepsWithClock.bindFrom failing rule
                (() => k (Known now way))
                next
                (later (Known now way))
                (steps now way kept)
                after)
            (why was =>
              Sql.StepsWithClock.bindFrom failing rule (() => k (Broken why)) next (later (Broken why)) was after)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now kept =>
              let was := steps now kept
              match write.apply now with
                | Ok _ => (
                  was.left,
                  Sql.StepsWithClock.bindFrom failing rule
                    (() => k (Ok (Ok ())))
                    next
                    (later (Ok (Ok ())))
                    was.right
                    after
                )
                | Err clash =>
                  Sql.StepsWithClock.bindFrom failing rule
                    (() => k (Ok (Err clash)))
                    next
                    (later (Ok (Err clash)))
                    was
                    after)
            (why was => Sql.StepsWithClock.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing steps
            (steps now way kept =>
              let was := steps now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.StepsWithClock.bindFrom failing rule
                    (() => k (Ok (Ok key)))
                    next
                    (later (Ok (Ok key)))
                    was.right
                    after
                )
                | Err clash =>
                  Sql.StepsWithClock.bindFrom failing rule
                    (() => k (Ok (Err clash)))
                    next
                    (later (Ok (Err clash)))
                    was
                    after)
            (why was => Sql.StepsWithClock.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => steps
            | Begin _ =>
              Sql.Stepping.asksOf failing steps
                (steps => Sql.StepsWithClock.bindFrom failing rule (() => k (Ok ())) next (later (Ok ())) steps after)
                (why was =>
                  Sql.StepsWithClock.bindFrom failing rule (() => k (Err why)) next (later (Err why)) was after)
            | _ => Sql.StepsWithClock.bindFrom failing rule (() => k (Ok ())) next (later (Ok ())) steps after

--| [`Sql.Steps.bind`] for a program that may read the clock.
theorem Sql.StepsWithClock.bind ∀ [failing: Bool] [rule: db → Prop]
    [first: () → {Sql db, Fail, Clock, Throw r} a] [next: a → {Sql db, Fail, Clock, Throw r} b]
    (steps: Sql.Stepping.StepsWithClock failing rule first)
    (after: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => next x)):
    Sql.Stepping.StepsWithClock failing rule (() => next (first ())) :=
  Sql.StepsWithClock.bindFrom failing rule first next
    (Effect.Always.tree (x => Unit) (first ()) (Effect.alwaysUnit (first ())))
    steps
    after

--| [`Sql.Steps.mapAnswer`] for a program that may read the clock.
theorem Sql.StepsWithClock.mapAnswer ∀ [failing: Bool] [rule: db → Prop]
    [prog: () → {Sql db, Fail, Clock, Throw r} a] [f: a → b]
    (steps: Sql.Stepping.StepsWithClock failing rule prog):
    Sql.Stepping.StepsWithClock failing rule (() => f (prog ())) :=
  Sql.StepsWithClock.bind [next := x => f x] steps (_ => byComputing)

--| [`Sql.Steps.ifElse`] for a program that reads the clock.
theorem Sql.StepsWithClock.ifElse ∀ [failing: Bool] [rule: db → Prop]
    [asked: Bool] [yes no: () → {Sql db, Fail, Clock, Throw r} a]
    (whenTrue: Sql.Stepping.StepsWithClock failing rule yes)
    (whenFalse: Sql.Stepping.StepsWithClock failing rule no):
    Sql.Stepping.StepsWithClock failing rule (() => if asked then yes () else no ()) :=
  match asked with
    | True => whenTrue
    | False => whenFalse

--| [`Sql.Steps.flatMap`] for a program that may read the clock.
theorem Sql.StepsWithClock.flatMap ∀ [failing: Bool] [rule: db → Prop]
    [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} List b]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x)):
    Sql.Stepping.StepsWithClock failing rule (() => xs.flatMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [first := () => f x] [next := y => y ++ rest.flatMap f] (each x) (y =>
      Sql.StepsWithClock.bind
        [first := () => rest.flatMap f]
        [next := all => y ++ all]
        (Sql.StepsWithClock.flatMap [f := f] each)
        (all => byComputing))

--| [`Sql.Steps.flatMapThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.flatMapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} List b] [next: List b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.StepsWithClock failing rule (() => next all)):
    Sql.Stepping.StepsWithClock failing rule (() => next (xs.flatMap f)) :=
  Sql.StepsWithClock.bind [first := () => xs.flatMap f] (Sql.StepsWithClock.flatMap [f := f] each) after

--| [`Sql.Steps.map`] for a program that may read the clock.
theorem Sql.StepsWithClock.map ∀ [failing: Bool] [rule: db → Prop]
    [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} b]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x)):
    Sql.Stepping.StepsWithClock failing rule (() => xs.map f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [first := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.StepsWithClock.bind
        [first := () => rest.map f]
        [next := all => [y, ..all]]
        (Sql.StepsWithClock.map [f := f] each)
        (all => byComputing))

--| [`Sql.Steps.mapThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.mapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} b] [next: List b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.StepsWithClock failing rule (() => next all)):
    Sql.Stepping.StepsWithClock failing rule (() => next (xs.map f)) :=
  Sql.StepsWithClock.bind [first := () => xs.map f] (Sql.StepsWithClock.map [f := f] each) after

--| [`Sql.Steps.forEach`] for a program that may read the clock.
theorem Sql.StepsWithClock.forEach ∀ [failing: Bool] [rule: db → Prop]
    [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} ()]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x)):
    Sql.Stepping.StepsWithClock failing rule (() => xs.forEach f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [first := () => f x] [next := _ => rest.forEach f] (each x) (_ =>
      Sql.StepsWithClock.forEach [f := f] each)

--| [`Sql.Steps.forEachThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.forEachThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} ()] [next: () → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x))
    (after: Sql.Stepping.StepsWithClock failing rule (() => next ())):
    Sql.Stepping.StepsWithClock failing rule (() => next (xs.forEach f)) :=
  Sql.StepsWithClock.bind [first := () => xs.forEach f] (Sql.StepsWithClock.forEach [f := f] each) (match | () => after)

--| [`Sql.Steps.filterMap`] for a program that may read the clock.
theorem Sql.StepsWithClock.filterMap ∀ [failing: Bool] [rule: db → Prop]
    [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} Option b]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x)):
    Sql.Stepping.StepsWithClock failing rule (() => xs.filterMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.StepsWithClock.bind [first := () => f x] [next := y => List.consSome y (rest.filterMap f)] (each x) (y =>
        Sql.StepsWithClock.bind
          [first := () => rest.filterMap f]
          [next := all => List.consSome y all]
          (Sql.StepsWithClock.filterMap [f := f] each)
          (all => byComputing))

--| [`Sql.Steps.filterMapThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.filterMapThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} Option b] [next: List b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f x))
    (after: ∀ (all: List b) => Sql.Stepping.StepsWithClock failing rule (() => next all)):
    Sql.Stepping.StepsWithClock failing rule (() => next (xs.filterMap f)) :=
  Sql.StepsWithClock.bind [first := () => xs.filterMap f] (Sql.StepsWithClock.filterMap [f := f] each) after

--| [`Sql.Steps.foldLeft`] for a program that may read the clock.
theorem Sql.StepsWithClock.foldLeft ∀ [failing: Bool] [rule: db → Prop] [xs: List a]
    [initial: b] [f: b → a → {Sql db, Fail, Clock, Throw r} b]
    (each: ∀ (total: b) (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f total x)):
    Sql.Stepping.StepsWithClock failing rule (() => xs.foldLeft initial f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.StepsWithClock.bind
        [first := () => f initial x]
        [next := total => rest.foldLeft total f]
        (each initial x)
        (total => Sql.StepsWithClock.foldLeft [f := f] each)

--| [`Sql.Steps.foldLeftThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.foldLeftThen ∀ [failing: Bool] [rule: db → Prop] [xs: List a] [initial: b]
    [f: b → a → {Sql db, Fail, Clock, Throw r} b] [next: b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (total: b) (x: a) => Sql.Stepping.StepsWithClock failing rule (() => f total x))
    (after: ∀ (total: b) => Sql.Stepping.StepsWithClock failing rule (() => next total)):
    Sql.Stepping.StepsWithClock failing rule (() => next (xs.foldLeft initial f)) :=
  Sql.StepsWithClock.bind [first := () => xs.foldLeft initial f] (Sql.StepsWithClock.foldLeft [f := f] each) after

--| A transaction from after its beginning.
def Sql.Stepping.closing (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a): {Sql db, Fail, Throw r} a :=
  match Fail.toResult (() => Throw.toResult body) with
    | Ok (Ok value) =>
      (Sql.mark (Commit closed)).mapError (.why) |> .orFail
      value
    | Ok (Err refusal) =>
      (Sql.mark (TakeBack closed)).mapError (.why) |> .orFail
      Throw.throw refusal
    | Err why =>
      let _ := Sql.mark (TakeBack closed)
      Fail.fail why

--| For the proof of [`Sql.Steps.transaction`], from after the transaction's
--| beginning: induction on the body, after which only the edge is left.
theorem Sql.Steps.closing ∀ (failing: Bool) (rule: db → Prop)
    (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (body ()))
    (first: Sql.Stepping.Steps failing rule body):
    Sql.Stepping.Steps failing rule (() => Sql.Stepping.closing closed body) :=
  match reify body with
    | return _ => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.Steps.closing failing rule closed
                (() => k (Known now way))
                (later (Known now way))
                (first now way kept))
            (why was => Sql.Steps.closing failing rule closed (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ => (
                  was.left,
                  Sql.Steps.closing failing rule closed (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right
                )
                | Err clash =>
                  Sql.Steps.closing failing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.Steps.closing failing rule closed (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right
                )
                | Err clash =>
                  Sql.Steps.closing failing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.Steps.closing failing rule closed (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.Steps.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.Steps.closing failing rule closed (() => k (Ok ())) (later (Ok ())) first

--| A transaction keeps the rule step by step if its body does; one that decides by
--| what it counted has [`Sql.keepsThenSteps`] and [`Sql.keepsThenCalling`].
theorem Sql.Steps.transaction ∀ [failing: Bool] [rule: db → Prop]
    [busy: Text → {Fail} r] [body: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Stepping.Steps failing rule body):
    Sql.Stepping.Steps failing rule (() => Sql.transaction (busy := busy) body) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        Sql.Stepping.asks failing
          (Sql.Steps.closing failing rule closed body
            (Effect.Always.tree (x => Unit) (body ()) (Effect.alwaysUnit (body ())))
            steps)
          (fault =>
            match reify (() => busy fault.why) with
              | return _ =>
                (match fault.busy with
                  | True => .impossible
                  | False => .impossible)
              | Fail.stop _, _ => .impossible)

--| [`Throw.never`] in a program that uses the database, with its row written
--| out: a function that never refuses has this row, and it is fitted to the row
--| of [`Sql.Steps`] as a whole.
def Sql.Stepping.unrefusing (prog: () → {Sql db, Fail, Throw Empty} a) (): {Sql db, Fail} a := Throw.never prog

--| For the proof of [`Sql.Steps.never`]: induction on the program, which can't
--| have thrown.
theorem Sql.Steps.neverFrom ∀ [r: Type] (failing: Bool) (rule: db → Prop) (prog: () → {Sql db, Fail, Throw Empty} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (first: Sql.Stepping.Steps failing rule prog):
    Sql.Stepping.Steps [r := r] failing rule (() => Sql.Stepping.unrefusing prog ()) :=
  match reify prog with
    | return x => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise none, _ => Empty.impossible none
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.Steps.neverFrom failing rule (() => k (Known now way)) (later (Known now way)) (first now way kept))
            (why was => Sql.Steps.neverFrom failing rule (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ =>
                  (was.left, Sql.Steps.neverFrom failing rule (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
                | Err clash => Sql.Steps.neverFrom failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.neverFrom failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) =>
                  (was.left, Sql.Steps.neverFrom failing rule (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right)
                | Err clash => Sql.Steps.neverFrom failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.neverFrom failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.Steps.neverFrom failing rule (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.Steps.neverFrom failing rule (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.Steps.neverFrom failing rule (() => k (Ok ())) (later (Ok ())) first

--| A function that never refuses, `{Sql db, Fail}`, and is a
--| `Throw.never (() => …)`: it keeps the rule step by step if what it runs does.
--| So a transaction in a worker is proved as any other is:
--| `Sql.Steps.never (Sql.Steps.transaction (now way kept => …))`. `r` is
--| whatever the program round it refuses with.
theorem Sql.Steps.never ∀ [r: Type] [failing: Bool] [rule: db → Prop] [prog: () → {Sql db, Fail, Throw Empty} a]
    (steps: Sql.Stepping.Steps failing rule prog):
    Sql.Stepping.Steps [r := r] failing rule (() => Sql.Stepping.unrefusing prog ()) :=
  Sql.Steps.neverFrom failing rule prog (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ()))) steps

--| For the proof of [`Sql.StepsWithClock.transaction`], from after the transaction's
--| beginning: induction on the body, after which only the edge is left.
theorem Sql.StepsWithClock.closing ∀ (failing: Bool) (rule: db → Prop)
    (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (body ()))
    (first: Sql.Stepping.Steps failing rule body):
    Sql.Stepping.StepsWithClock failing rule (() => Sql.Stepping.closing closed body) :=
  match reify body with
    | return _ => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.StepsWithClock.closing failing rule closed
                (() => k (Known now way))
                (later (Known now way))
                (first now way kept))
            (why was => Sql.StepsWithClock.closing failing rule closed (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ => (
                  was.left,
                  Sql.StepsWithClock.closing failing rule closed (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right
                )
                | Err clash =>
                  Sql.StepsWithClock.closing failing rule closed
                    (() => k (Ok (Err clash)))
                    (later (Ok (Err clash)))
                    was)
            (why was => Sql.StepsWithClock.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.StepsWithClock.closing failing rule closed (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right
                )
                | Err clash =>
                  Sql.StepsWithClock.closing failing rule closed
                    (() => k (Ok (Err clash)))
                    (later (Ok (Err clash)))
                    was)
            (why was => Sql.StepsWithClock.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.StepsWithClock.closing failing rule closed (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.StepsWithClock.closing failing rule closed (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.StepsWithClock.closing failing rule closed (() => k (Ok ())) (later (Ok ())) first

--| A transaction in a program that may read the clock: its body can't, so
--| its steps are [`Sql.Steps`].
theorem Sql.StepsWithClock.transaction ∀ [failing: Bool] [rule: db → Prop]
    [busy: Text → {Fail} r] [body: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Stepping.Steps failing rule body):
    Sql.Stepping.StepsWithClock failing rule (() => Sql.transaction (busy := busy) body) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        Sql.Stepping.asks failing
          (Sql.StepsWithClock.closing failing rule closed body
            (Effect.Always.tree (x => Unit) (body ()) (Effect.alwaysUnit (body ())))
            steps)
          (fault =>
            match reify (() => busy fault.why) with
              | return _ =>
                (match fault.busy with
                  | True => .impossible
                  | False => .impossible)
              | Fail.stop _, _ => .impossible)

--| For the proof of [`Sql.Steps.keeps`]: a program's steps are the same when its
--| refusals and failures are answered. Induction on the program.
theorem Sql.Steps.handled ∀ (failing: Bool) (rule: db → Prop) (service: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ()))
    (first: Sql.Stepping.Steps failing rule service):
    Sql.Stepping.Always (() => Sql.Stepping.steps failing rule (() => Fail.toResult (() => Throw.toResult service))) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.Steps.handled failing rule (() => k (Known now way)) (later (Known now way)) (first now way kept))
            (why was => Sql.Steps.handled failing rule (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ =>
                  (was.left, Sql.Steps.handled failing rule (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
                | Err clash => Sql.Steps.handled failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.handled failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) =>
                  (was.left, Sql.Steps.handled failing rule (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right)
                | Err clash => Sql.Steps.handled failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.handled failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.Steps.handled failing rule (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.Steps.handled failing rule (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.Steps.handled failing rule (() => k (Ok ())) (later (Ok ())) first

--| A program each of whose steps keeps the rule keeps it, whatever other
--| requests do meanwhile: [`Sql.keeps`], of the program with its refusals and
--| failures answered as a service answers them. Where a handler has a loop of
--| reads in a transaction,
--|
--|     Sql.Steps.keeps
--|       (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (x now way kept => byComputing)))
--|       before
--|
--| stands where `before` does for a handler without the loop.
theorem Sql.Steps.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [service: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Steps rule service) (before: rule start):
    Sql.keeps rule start way (() => Fail.toResult (() => Throw.toResult service)) :=
  Sql.Stepping.keeps rule start way
    (() => Fail.toResult (() => Throw.toResult service))
    (Sql.Steps.handled False rule service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      steps)
    before

--| [`Clock.fixed`] from the middle of a program that has paused for
--| `paused` microseconds.
def Sql.Stepping.clockFrom (at: Instant) (paused: Nat) (prog: () → {Clock | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Clock.now _, resume => soFar => resume at soFar
      | Clock.elapsed _, resume => soFar => resume (Duration.ofMicros soFar) soFar
      | Clock.pause length, resume => soFar => resume () (soFar + length.toMicros)
  run paused

--| For the proof of [`Sql.StepsWithClock.keeps`]: a program's steps are the same when its
--| refusals, failures and clock are answered. Induction on the program.
theorem Sql.StepsWithClock.handled ∀ (failing: Bool) (rule: db → Prop) (at: Instant)
    (paused: Nat) (service: () → {Sql db, Fail, Clock, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ()))
    (first: Sql.Stepping.StepsWithClock failing rule service):
    Sql.Stepping.Always (() =>
      Sql.Stepping.steps failing rule (() =>
        Sql.Stepping.clockFrom at paused (() => Fail.toResult (() => Throw.toResult service)))) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => Sql.StepsWithClock.handled failing rule at paused (() => k at) (later at) (first at)
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.StepsWithClock.handled failing rule at paused
            (() => k (Duration.ofMicros paused))
            (later (Duration.ofMicros paused))
            (first (Duration.ofMicros paused))
    | Clock.pause length, k =>
      match tree with
        | AlwaysCall later =>
          Sql.StepsWithClock.handled failing rule at (paused + length.toMicros) (() => k ()) (later ()) (first ())
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.StepsWithClock.handled failing rule at paused
                (() => k (Known now way))
                (later (Known now way))
                (first now way kept))
            (why was =>
              Sql.StepsWithClock.handled failing rule at paused (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ => (
                  was.left,
                  Sql.StepsWithClock.handled failing rule at paused
                    (() => k (Ok (Ok ())))
                    (later (Ok (Ok ())))
                    was.right
                )
                | Err clash =>
                  Sql.StepsWithClock.handled failing rule at paused
                    (() => k (Ok (Err clash)))
                    (later (Ok (Err clash)))
                    was)
            (why was => Sql.StepsWithClock.handled failing rule at paused (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.StepsWithClock.handled failing rule at paused
                    (() => k (Ok (Ok key)))
                    (later (Ok (Ok key)))
                    was.right
                )
                | Err clash =>
                  Sql.StepsWithClock.handled failing rule at paused
                    (() => k (Ok (Err clash)))
                    (later (Ok (Err clash)))
                    was)
            (why was => Sql.StepsWithClock.handled failing rule at paused (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.StepsWithClock.handled failing rule at paused (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.StepsWithClock.handled failing rule at paused (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.StepsWithClock.handled failing rule at paused (() => k (Ok ())) (later (Ok ())) first

--| [`Sql.Steps.keeps`] for a program that may read the clock, run at one
--| moment.
theorem Sql.StepsWithClock.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way]
    [at: Instant] [service: () → {Sql db, Fail, Clock, Throw r} a]
    (steps: Sql.StepsWithClock rule service) (before: rule start):
    Sql.keeps rule start way (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult service))) :=
  Sql.Stepping.keeps rule start way
    (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult service)))
    (Sql.StepsWithClock.handled False rule at 0 service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      steps)
    before
