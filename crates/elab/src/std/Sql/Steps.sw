-- Handlers that loop over what they read, for `Sql.keeps`: a program each of
-- whose operations keeps the rule, whatever state it finds, keeps it. A file
-- of its own, so that only the proofs that use it load it.
namespace Sql
import Effect (Effects, AlwaysIn, CompIn)
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known)
import Sql.Mark (Begin, Commit, TakeBack, Spoil, Unmeant)

--| What `next` makes of the value `first` comes to.
def Sql.Stepping.after (first: () → b) (next: b → c): c := next (first ())

--| `holds` comes to a proposition that is true, whatever the other abilities
--| it uses answer.
def Sql.Stepping.Always [e: Effects] (holds: () → {e} Prop): Prop :=
  Sql.Stepping.after [b := CompIn e Prop] holds (AlwaysIn (it => it) e)

--| Whether what `prog` does to the database keeps `rule` step by step: each
--| write and each add, done to any state that keeps the rule, leaves one that
--| does. A read, whatever it answers, changes nothing, so it asks nothing. The
--| program is followed with every answer it could get, from the database at
--| each step any state that keeps the rule, not the one the step before left:
--| the state may be other requests' work. Of a program that sends text with
--| no meaning it can't be proved ([`Sql.NeedsMeaning`]).
--|
--| [`Sql.Steps`] and [`Sql.StepsWithClock`] are this, of the two kinds of
--| program a service has.
def Sql.Stepping.steps [e: Effects] (rule: db → Prop) (prog: () → {Sql db | e} a): {e} Prop :=
  handle prog() with
    | return _ => True
    | Sql.ask _, resume => ∀ (now: db) (way: Sql.Way) => rule now → Sql.Stepping.Always (() => resume (Known now way))
    | Sql.write write, resume =>
      ∀ (now: db) => rule now
        → (match write.apply now with
          | Ok after => rule after ∧ Sql.Stepping.Always (() => resume (Ok (Ok ())))
          | Err clash => Sql.Stepping.Always (() => resume (Ok (Err clash))))
    | Sql.add add, resume =>
      ∀ (now: db) (way: Sql.Way) => rule now
        → (match add.onModel way now with
          | Ok saved => rule saved.snd ∧ Sql.Stepping.Always (() => resume (Ok (Ok saved.fst)))
          | Err clash => Sql.Stepping.Always (() => resume (Ok (Err clash))))
    | Sql.mark mark, resume =>
      match mark with
        | Unmeant text => Sql.NeedsMeaning text
        | _ => Sql.Stepping.Always (() => resume (Ok ()))

--| Every step of `prog` keeps `rule`: a way to prove [`Sql.keeps`] of a
--| program that loops, or reads much and writes little. The program may use
--| the database, `Fail` and one `Throw`, as the body of a transaction does;
--| [`Sql.StepsWithClock`] is the same for one that reads the clock too.
--|
--| Whatever only reads keeps every rule this way: each step is a read, and
--| its proof takes what a read finds and goes on, `now way kept => …`, to
--| `byComputing` at the program's end. [`Sql.Steps.flatMap`],
--| [`Sql.Steps.map`] and [`Sql.Steps.forEach`] take a loop at one go, asking
--| the same of what it does with one element, `flatMapThen` and its like are
--| for a loop the program goes on from, and [`Sql.Steps.bind`] takes any
--| part of a program whose answer the rest uses.
--|
--| It asks more than `Sql.keeps` does: each write must keep the rule on its
--| own, from any state that keeps it. So a program that keeps the rule
--| because of what it read before it wrote, in one transaction, isn't
--| proved this way, though it may keep it; nor is one that breaks the rule
--| inside a transaction and mends it before the end. `e` is nothing: it lets
--| the program's abilities be named here.
def Sql.Steps [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Throw r | e} a): Prop :=
  Sql.Stepping.Always (() => Sql.Stepping.steps rule prog)

--| [`Sql.Steps`] for a program that may read the clock as well. Its laws have
--| the same names, and [`Sql.StepsWithClock.transaction`] goes from one to the
--| other.
def Sql.StepsWithClock [e: Effects] (rule: db → Prop) (prog: () → {Sql db, Fail, Clock, Throw r | e} a): Prop :=
  Sql.Stepping.Always (() => Sql.Stepping.steps rule prog)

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
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps rule prog)):
    (Sql.piecesFrom prog inside).Keeps rule (left _ => rule left) :=
  match reify prog with
    | return x => ruled.left
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => inside.nextKeeps _ rule _ ruled (on isRuled =>
          Sql.Stepping.keepsFrom rule
            (() => k (Known on.world.now on.world.way))
            (later _)
            on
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
    (steps: Sql.Stepping.Always (() => Sql.Stepping.steps rule prog)) (before: rule start):
    Sql.keeps rule start way prog :=
  Sql.Stepping.keepsFrom rule prog
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    { world = { now = start, kept = [], way }, used = False }
    (before, (state none => Void.impossible none))
    steps

--| For the proof of [`Sql.Steps.bind`]: induction on the first part, whose steps
--| are the whole program's until it ends.
theorem Sql.Steps.bindFrom ∀ (rule: db → Prop)
    (prog: () → {Sql db, Fail, Throw r} a) (next: a → {Sql db, Fail, Throw r} b)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (first: Sql.Steps rule prog)
    (after: ∀ (x: a) => Sql.Steps rule (() => next x)):
    Sql.Steps rule (() => next (prog ())) :=
  match reify prog with
    | return x => after x
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.Steps.bindFrom rule (() => k (Known now way)) next (later (Known now way)) (first now way kept) after
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ =>
              (was.left, Sql.Steps.bindFrom rule (() => k (Ok (Ok ()))) next (later (Ok (Ok ()))) was.right after)
            | Err clash => Sql.Steps.bindFrom rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) =>
              (was.left, Sql.Steps.bindFrom rule (() => k (Ok (Ok key))) next (later (Ok (Ok key))) was.right after)
            | Err clash => Sql.Steps.bindFrom rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.Steps.bindFrom rule (() => k (Ok ())) next (later (Ok ())) first after

--| A program whose first part keeps the rule step by step, and whose rest
--| does whatever the first part comes to, does so as a whole. For the rest the
--| first part's answer is any value: when more has to be known of it, follow
--| the steps instead.
theorem Sql.Steps.bind ∀ [rule: db → Prop] [prog: () → {Sql db, Fail, Throw r} a] [next: a → {Sql db, Fail, Throw r} b]
    (first: Sql.Steps rule prog)
    (after: ∀ (x: a) => Sql.Steps rule (() => next x)):
    Sql.Steps rule (() => next (prog ())) :=
  Sql.Steps.bindFrom rule prog next (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ()))) first after

--| A program that is a `flatMap` whose function uses the database: each step
--| keeps the rule if each step of the function does, for any element. For a
--| loop of reads that is one word, `Sql.Steps.flatMap (x now way kept => byComputing)`.
theorem Sql.Steps.flatMap ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} List b]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x)):
    Sql.Steps rule (() => xs.flatMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.Steps.bind [prog := () => f x] [next := y => y ++ rest.flatMap f] (each x) (y =>
      Sql.Steps.bind [prog := () => rest.flatMap f] [next := all => y ++ all] (Sql.Steps.flatMap [f := f] each) (all =>
        byComputing))

--| [`Sql.Steps.flatMap`] and what the program does next with the list, `after`,
--| whatever is in it: `Sql.Steps.flatMapThen (x now way kept => byComputing) (all => byComputing)`
--| for a loop of reads whose list is then answered.
theorem Sql.Steps.flatMapThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} List b] [next: List b → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x))
    (after: ∀ (all: List b) => Sql.Steps rule (() => next all)):
    Sql.Steps rule (() => next (xs.flatMap f)) :=
  Sql.Steps.bind [prog := () => xs.flatMap f] (Sql.Steps.flatMap [f := f] each) after

--| A program that is a `map` whose function uses the database: each step
--| keeps the rule if each step of the function does, for any element. For a
--| loop of reads that is one word, `Sql.Steps.map (x now way kept => byComputing)`.
theorem Sql.Steps.map ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} b]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x)):
    Sql.Steps rule (() => xs.map f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.Steps.bind [prog := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.Steps.bind [prog := () => rest.map f] [next := all => [y, ..all]] (Sql.Steps.map [f := f] each) (all =>
        byComputing))

--| [`Sql.Steps.map`] and what the program does next with the list, `after`,
--| whatever is in it: `Sql.Steps.mapThen (x now way kept => byComputing) (all => byComputing)`
--| for a loop of reads whose list is then answered.
theorem Sql.Steps.mapThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} b] [next: List b → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x))
    (after: ∀ (all: List b) => Sql.Steps rule (() => next all)):
    Sql.Steps rule (() => next (xs.map f)) :=
  Sql.Steps.bind [prog := () => xs.map f] (Sql.Steps.map [f := f] each) after

--| A program that is a `forEach`. A loop that writes keeps the rule when what
--| it does with any one element does, from any state that keeps it.
theorem Sql.Steps.forEach ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Throw r} ()]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x)):
    Sql.Steps rule (() => xs.forEach f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      Sql.Steps.bind [prog := () => f x] [next := _ => rest.forEach f] (each x) (_ => Sql.Steps.forEach [f := f] each)

--| [`Sql.Steps.forEach`] and what the program does next.
theorem Sql.Steps.forEachThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Throw r} ()] [next: () → {Sql db, Fail, Throw r} c]
    (each: ∀ (x: a) => Sql.Steps rule (() => f x))
    (after: Sql.Steps rule (() => next ())):
    Sql.Steps rule (() => next (xs.forEach f)) :=
  Sql.Steps.bind [prog := () => xs.forEach f] (Sql.Steps.forEach [f := f] each) (match | () => after)

--| For the proof of [`Sql.StepsWithClock.bind`]: induction on the first part, whose steps
--| are the whole program's until it ends.
theorem Sql.StepsWithClock.bindFrom ∀ (rule: db → Prop)
    (prog: () → {Sql db, Fail, Clock, Throw r} a) (next: a → {Sql db, Fail, Clock, Throw r} b)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (first: Sql.StepsWithClock rule prog)
    (after: ∀ (x: a) => Sql.StepsWithClock rule (() => next x)):
    Sql.StepsWithClock rule (() => next (prog ())) :=
  match reify prog with
    | return x => after x
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => time =>
          Sql.StepsWithClock.bindFrom rule (() => k time) next (later time) (first time) after
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later => soFar =>
          Sql.StepsWithClock.bindFrom rule (() => k soFar) next (later soFar) (first soFar) after
    | Clock.pause _, k =>
      match tree with
        | AlwaysCall later =>
          match
            | () => Sql.StepsWithClock.bindFrom rule (() => k ()) next (later ()) (first ()) after
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.StepsWithClock.bindFrom rule
            (() => k (Known now way))
            next
            (later (Known now way))
            (first now way kept)
            after
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ => (
              was.left,
              Sql.StepsWithClock.bindFrom rule (() => k (Ok (Ok ()))) next (later (Ok (Ok ()))) was.right after
            )
            | Err clash =>
              Sql.StepsWithClock.bindFrom rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) => (
              was.left,
              Sql.StepsWithClock.bindFrom rule (() => k (Ok (Ok key))) next (later (Ok (Ok key))) was.right after
            )
            | Err clash =>
              Sql.StepsWithClock.bindFrom rule (() => k (Ok (Err clash))) next (later (Ok (Err clash))) was after
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.StepsWithClock.bindFrom rule (() => k (Ok ())) next (later (Ok ())) first after

--| [`Sql.Steps.bind`] for a program that may read the clock.
theorem Sql.StepsWithClock.bind ∀ [rule: db → Prop]
    [prog: () → {Sql db, Fail, Clock, Throw r} a] [next: a → {Sql db, Fail, Clock, Throw r} b]
    (first: Sql.StepsWithClock rule prog)
    (after: ∀ (x: a) => Sql.StepsWithClock rule (() => next x)):
    Sql.StepsWithClock rule (() => next (prog ())) :=
  Sql.StepsWithClock.bindFrom rule prog next
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    first
    after

--| [`Sql.Steps.flatMap`] for a program that may read the clock.
theorem Sql.StepsWithClock.flatMap ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} List b]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x)):
    Sql.StepsWithClock rule (() => xs.flatMap f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [prog := () => f x] [next := y => y ++ rest.flatMap f] (each x) (y =>
      Sql.StepsWithClock.bind
        [prog := () => rest.flatMap f]
        [next := all => y ++ all]
        (Sql.StepsWithClock.flatMap [f := f] each)
        (all => byComputing))

--| [`Sql.Steps.flatMapThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.flatMapThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} List b] [next: List b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x))
    (after: ∀ (all: List b) => Sql.StepsWithClock rule (() => next all)):
    Sql.StepsWithClock rule (() => next (xs.flatMap f)) :=
  Sql.StepsWithClock.bind [prog := () => xs.flatMap f] (Sql.StepsWithClock.flatMap [f := f] each) after

--| [`Sql.Steps.map`] for a program that may read the clock.
theorem Sql.StepsWithClock.map ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} b]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x)):
    Sql.StepsWithClock rule (() => xs.map f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [prog := () => f x] [next := y => [y, ..rest.map f]] (each x) (y =>
      Sql.StepsWithClock.bind
        [prog := () => rest.map f]
        [next := all => [y, ..all]]
        (Sql.StepsWithClock.map [f := f] each)
        (all => byComputing))

--| [`Sql.Steps.mapThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.mapThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} b] [next: List b → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x))
    (after: ∀ (all: List b) => Sql.StepsWithClock rule (() => next all)):
    Sql.StepsWithClock rule (() => next (xs.map f)) :=
  Sql.StepsWithClock.bind [prog := () => xs.map f] (Sql.StepsWithClock.map [f := f] each) after

--| [`Sql.Steps.forEach`] for a program that may read the clock.
theorem Sql.StepsWithClock.forEach ∀ [rule: db → Prop] [xs: List a] [f: a → {Sql db, Fail, Clock, Throw r} ()]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x)):
    Sql.StepsWithClock rule (() => xs.forEach f) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => Sql.StepsWithClock.bind [prog := () => f x] [next := _ => rest.forEach f] (each x) (_ =>
      Sql.StepsWithClock.forEach [f := f] each)

--| [`Sql.Steps.forEachThen`] for a program that may read the clock.
theorem Sql.StepsWithClock.forEachThen ∀ [rule: db → Prop] [xs: List a]
    [f: a → {Sql db, Fail, Clock, Throw r} ()] [next: () → {Sql db, Fail, Clock, Throw r} c]
    (each: ∀ (x: a) => Sql.StepsWithClock rule (() => f x))
    (after: Sql.StepsWithClock rule (() => next ())):
    Sql.StepsWithClock rule (() => next (xs.forEach f)) :=
  Sql.StepsWithClock.bind [prog := () => xs.forEach f] (Sql.StepsWithClock.forEach [f := f] each) (match | () => after)

--| A transaction from after its beginning.
def Sql.Stepping.closing (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a): {Sql db, Fail, Throw r} a :=
  match Fail.toResult (() => Throw.toResult body) with
    | Ok (Ok value) =>
      (Sql.mark (Commit closed)).orFail
      value
    | Ok (Err refusal) =>
      (Sql.mark (TakeBack closed)).orFail
      Throw.throw refusal
    | Err why =>
      let _ := Sql.mark (TakeBack closed)
      Fail.fail why

--| For the proof of [`Sql.Steps.transaction`], from after the transaction's
--| beginning: induction on the body, after which only the edge is left.
theorem Sql.Steps.closing ∀ (rule: db → Prop) (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (body ()))
    (first: Sql.Steps rule body):
    Sql.Steps rule (() => Sql.Stepping.closing closed body) :=
  match reify body with
    | return _ => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.Steps.closing rule closed (() => k (Known now way)) (later (Known now way)) (first now way kept)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ => (was.left, Sql.Steps.closing rule closed (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
            | Err clash => Sql.Steps.closing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) =>
              (was.left, Sql.Steps.closing rule closed (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right)
            | Err clash => Sql.Steps.closing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.Steps.closing rule closed (() => k (Ok ())) (later (Ok ())) first

--| A transaction keeps the rule step by step if its body does.
theorem Sql.Steps.transaction ∀ [rule: db → Prop] [body: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Steps rule body):
    Sql.Steps rule (() => Sql.transaction body) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        Sql.Steps.closing rule closed body
          (Effect.Always.tree (x => Unit) (body ()) (Effect.alwaysUnit (body ())))
          steps

--| For the proof of [`Sql.StepsWithClock.transaction`], from after the transaction's
--| beginning: induction on the body, after which only the edge is left.
theorem Sql.StepsWithClock.closing ∀ (rule: db → Prop) (closed: Sql.Closed) (body: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (body ()))
    (first: Sql.Steps rule body):
    Sql.StepsWithClock rule (() => Sql.Stepping.closing closed body) :=
  match reify body with
    | return _ => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.StepsWithClock.closing rule closed (() => k (Known now way)) (later (Known now way)) (first now way kept)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ =>
              (was.left, Sql.StepsWithClock.closing rule closed (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
            | Err clash =>
              Sql.StepsWithClock.closing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) =>
              (was.left, Sql.StepsWithClock.closing rule closed (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right)
            | Err clash =>
              Sql.StepsWithClock.closing rule closed (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.StepsWithClock.closing rule closed (() => k (Ok ())) (later (Ok ())) first

--| A transaction in a program that may read the clock: its body can't, so
--| its steps are [`Sql.Steps`].
theorem Sql.StepsWithClock.transaction ∀ [rule: db → Prop] [body: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Steps rule body):
    Sql.StepsWithClock rule (() => Sql.transaction body) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        Sql.StepsWithClock.closing rule closed body
          (Effect.Always.tree (x => Unit) (body ()) (Effect.alwaysUnit (body ())))
          steps

--| For the proof of [`Sql.Steps.keeps`]: a program's steps are the same when its
--| refusals and failures are answered. Induction on the program.
theorem Sql.Steps.handled ∀ (rule: db → Prop) (service: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ()))
    (first: Sql.Steps rule service):
    Sql.Stepping.Always (() => Sql.Stepping.steps rule (() => Fail.toResult (() => Throw.toResult service))) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.Steps.handled rule (() => k (Known now way)) (later (Known now way)) (first now way kept)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ => (was.left, Sql.Steps.handled rule (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
            | Err clash => Sql.Steps.handled rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) => (was.left, Sql.Steps.handled rule (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right)
            | Err clash => Sql.Steps.handled rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.Steps.handled rule (() => k (Ok ())) (later (Ok ())) first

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
    (Sql.Steps.handled rule service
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
theorem Sql.StepsWithClock.handled ∀ (rule: db → Prop) (at: Instant)
    (paused: Nat) (service: () → {Sql db, Fail, Clock, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (service ()))
    (first: Sql.StepsWithClock rule service):
    Sql.Stepping.Always (() =>
      Sql.Stepping.steps rule (() =>
        Sql.Stepping.clockFrom at paused (() => Fail.toResult (() => Throw.toResult service)))) :=
  match reify service with
    | return _ => byComputing
    | Fail.stop _, _ => byComputing
    | Throw.raise _, _ => byComputing
    | Clock.now _, k =>
      match tree with
        | AlwaysCall later => Sql.StepsWithClock.handled rule at paused (() => k at) (later at) (first at)
    | Clock.elapsed _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.StepsWithClock.handled rule at paused
            (() => k (Duration.ofMicros paused))
            (later (Duration.ofMicros paused))
            (first (Duration.ofMicros paused))
    | Clock.pause length, k =>
      match tree with
        | AlwaysCall later =>
          Sql.StepsWithClock.handled rule at (paused + length.toMicros) (() => k ()) (later ()) (first ())
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          Sql.StepsWithClock.handled rule at paused
            (() => k (Known now way))
            (later (Known now way))
            (first now way kept)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later => now kept =>
          let was := first now kept
          match write.apply now with
            | Ok _ => (
              was.left,
              Sql.StepsWithClock.handled rule at paused (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right
            )
            | Err clash =>
              Sql.StepsWithClock.handled rule at paused (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later => now way kept =>
          let was := first now way kept
          match add.onModel way now with
            | Ok (key, _) => (
              was.left,
              Sql.StepsWithClock.handled rule at paused (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right
            )
            | Err clash =>
              Sql.StepsWithClock.handled rule at paused (() => k (Ok (Err clash))) (later (Ok (Err clash))) was
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | _ => Sql.StepsWithClock.handled rule at paused (() => k (Ok ())) (later (Ok ())) first

--| [`Sql.Steps.keeps`] for a program that may read the clock, run at one
--| moment.
theorem Sql.StepsWithClock.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way]
    [at: Instant] [service: () → {Sql db, Fail, Clock, Throw r} a]
    (steps: Sql.StepsWithClock rule service) (before: rule start):
    Sql.keeps rule start way (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult service))) :=
  Sql.Stepping.keeps rule start way
    (() => Clock.fixed at (() => Fail.toResult (() => Throw.toResult service)))
    (Sql.StepsWithClock.handled rule at 0 service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      steps)
    before
