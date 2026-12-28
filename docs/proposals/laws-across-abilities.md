# One law for a handler, whatever else the service performs (SW-8536)

**Status:** design note, 26 December 2026. A paper lane: nothing in the
library, the elaborator or the kernel was changed. Probes ran with the
compiler of batch 70 on this branch's library (batch 71), as single loose
files; they are beside this note in
[laws-across-abilities/](laws-across-abilities/). Labels: **[measured]** (a
probe here), **[read]** (the code or a doc), **[cited]** (an outside source,
opened), **[judged]** (my reasoning, not run).

## 1. The problem

A rule about the database is proved one handler at a time ("booking keeps
every job with an owner"), then for the service from its handlers. A proof
runs the handler down to its database operations with `Sql.outcome`. A
service that reads the clock runs every handler at a time, `Sql.outcomeAt`;
one that asks for random bytes runs them on a source, `Sql.outcomeFrom`;
one that does both, `Sql.outcomeAtFrom`. A theorem about a handler that
needs neither is carried into the service by a law, and there is a law for
each pair "what the handler performs, what the service performs":
`keepsWithClock`, `keepsWithEntropy`, `keepsAtWithEntropy`,
`keepsWithClockAndEntropy`, each twice (`keeps`, `keepsAnswering`): 8 laws
and 4 inductions over every operation, 337 lines in `Sql/KeepsWithClock.sw`
and `Sql/KeepsWithEntropy.sw` **[read]**. With n such abilities there are
3ⁿ − 2ⁿ pairs: 5 for two (one isn't written), 19 for three. The laws can't
be chained ("the clock's, then Entropy's"), and SW-8467 found no general
form that applies to a real service.

## 2. The cause

**A move is a function that waits for its computation.** A computation is a
tree of operations. Used in a row with more abilities it is *moved*:
`Effect.translate m c`, where `m` says where each operation goes
(`effects.rs`, `lift_plain` and `mapping`; core.md, "Computation mode")
**[read]**. `translate` works down the tree, so on a tree not known yet (a
theorem's `service ()`, a handler stuck on `request.bearer`) it waits. Two
moves round such a tree stay two.

```
def one (c: () → {Fail} Nat) (): {Fail, Clock} Nat := c ()
def two (c: () → {Fail, Clock} Nat) (): {Fail, Clock, Entropy} Nat := c ()
def direct (c: () → {Fail} Nat) (): {Fail, Clock, Entropy} Nat := c ()
theorem twoSteps ∀ (c: () → {Fail} Nat): two (one c) () = direct c () := byComputing   -- refused
```

The terms (`dev term --core`) **[measured, two-moves.sw.txt]**:

```
one    = c _ => translate (sigCase sigLeft sigFromNo) (c ())
two    = c _ => translate (sigCase sigLeft (sigCase (sigCompose sigLeft sigRight) sigFromNo)) (c ())
direct = c _ => translate (sigCase sigLeft sigFromNo) (c ())
```

so the theorem asks `translate m₂ (translate m₁ (c ())) = translate m₃ (c ())`.
Once `c` is a program both sides compute and agree (the file's second
theorem).

**It has two halves, and both are missing** **[measured,
joined-moves.sw.txt]**:

1. *Two moves are one.* `translate m₂ (translate m₁ c) = translate
   (sigCompose m₁ m₂) c` is true and provable (9 lines, by induction, with
   function extensionality), and not in the library. It is an equation, not
   a computation.
2. *The joined mapping is the direct one.* After rewriting with (1) the
   proof still fails: `o => caseInject … (caseInject … o)` against
   `caseInject …`. A mapping is a function by cases on which ability an
   operation belongs to; two such functions that agree on every case are
   not equal by computing, only case by case.

**Not the elaborator's choice.** It writes one move at each use, as above.
The two meet later, when one definition's body is put inside another's: in
a service, the handler is moved into the routes' row where the routes are
written, and that into the statement's row by `everyRespond`'s `holds`. No
way of writing a single move reaches both **[judged]**. **Not the library's
statements** either, beyond this: a statement can't be general in the row,
because a row variable stands only at a row's end and the kept order puts
`Clock` and `Entropy` before `Sql`, so "any abilities besides" is a
different row from the service's, and using it is itself a move
**[read: core.md "Rows"; SW-8467's first form]**.

One more thing found: the refusal reads "computing both sides gives `c ()`
and `c ()`", because moves aren't shown. The next note names the mappings,
which is the only clue.

## 3. What other systems do

- **Lean 4** has the same shape and no rule for it. A lift through two
  layers is two nested calls: the transitive instance of `MonadLiftT` is
  `monadLift x := MonadLift.monadLift (monadLift x)`
  **[cited: [Init/Prelude.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean)]**.
  Its kernel's equality is β, δ, ι, ζ, η and proof irrelevance, with nothing
  that joins nested maps **[cited: [reference, The Type System](https://lean-lang.org/doc/reference/latest/The-Type-System/)]**.
  Casts are tidied by rewriting with tagged lemmas, `norm_cast`: it "returns
  a proof that the resulting expression is equal to the input" and "works
  even in the absence of definitional equalities"
  **[cited: [Lewis and Madelaine 2020](https://arxiv.org/abs/2001.10594)]**.
- **A kernel rule exists in the literature.** Laurent, Lennon-Bertrand and
  Maillard add "definitional functor laws" (a map of a map is one map, the
  identity map is nothing) to a type theory, and mechanise that checking
  stays decidable, for lists **[cited: [ESOP 2024](https://arxiv.org/abs/2310.14929)]**.
  Agda lets a user add such equations as rewrite rules, with a confluence
  check **[cited: [Cockx, Tabareau, Winterhalter, POPL 2021](https://popl21.sigplan.org/details/POPL-2021-research-papers/60/The-Taming-of-the-Rew-A-Type-Theory-with-Computational-Assumptions)]**.
- **Languages that only run programs** join adjacent coercions for speed
  and space, not for proofs: the coercion calculi of gradual typing
  (λS "is equipped with a composition function that compresses consecutive
  coercions", **[cited: [as described here](https://ar5iv.labs.arxiv.org/html/1908.02414)]**),
  and Koka's "open floating", which floats row adjustments up and combines
  them (**not verified**: seen only as a search snippet of Furudono, Cong,
  Masuhara and Leijen, TFP 2022). Effekt passes capabilities and has no
  term for a move; whether its region evidence composes was **not
  verified**.

## 4. The options

| | Option | What it gives | Cost | Tried |
|---|---|---|---|---|
| A | **No law: state each handler's theorem with the service's own run.** `bookedKeeps` says `Sql.outcomeFrom source (…)` itself | no carrying at all for a handler proved by computing | none in the library; a statement gains `source` (or `now`) when its service gains the ability | **[measured]** four handlers of two services, proofs unchanged: signing-in-direct.sw.txt, own-runner.sw.txt |
| B | **One law for "this handler hands every other operation on"**, `Effect.passes`: a handler that passes the smaller row's operations through undoes the move. Each case is then `passes … (s o rest => cases)` | the library's three inductions over every operation (101 lines) become three 3-line proofs; a new ability's handler needs no induction | 30 lines in `Effect/Laws.sw` (two laws); still one small proof for each pair | **[measured]** passes.sw.txt |
| C | **The service's own run and own law.** The service defines how its handlers are run (3 lines), proves with B that an unused clock and source change nothing (3 lines), and carries a plain `Sql.outcome` theorem with it (4 lines) | nothing in the library for each combination; works for any abilities, a user's own included | 14 lines in the service, once; the line with `passes` is cryptic | **[measured]** two services whole: signing-in-with-clock.sw.txt (through `Http.Routes.everyRespond`), own-runner.sw.txt |
| D | The equation: `translateTwice`, used with `rewrite` | chains two laws, in principle | stops at half 2: each pair of rows also needs "the joined mapping is the direct one", by cases | **[measured]** it stops there: joined-moves.sw.txt |
| E | Elaborator: one move where there are two, or a normal form for moves | nothing: the moves meet after elaboration | | **[judged]**, from the terms |
| F | Kernel: moves that join by conversion | `twoSteps` by computing; laws chain | a rule on a waiting `translate` whose computation is itself a `translate` (pinned to the library's definition, as the natives are), **and** mappings that compare: either the kernel compares functions out of a row case by case, or rows and mappings are redone as data (positions), which touches `effects.rs`, core `Effect.sw` and every hash. Core.md, a soundness review. Several lanes | not tried |

**On F.** *Sound:* the rule states an equation provable in the theory
today (D above, half 1), so it makes nothing true that wasn't; it does make
the kernel's equality rest on function extensionality for that one
function **[judged]**. *Decidable and cheap:* the rule fires on the head of
a stuck term and each firing removes a `translate`, so it ends; it must
agree with computing `translate` on a known tree, which it does when both
mappings are constructors (they are, as the elaborator builds them)
**[judged, checked by hand for one step, not mechanised]**. The second half
is the dear one. **And it still isn't one law:** with F, laws chain, so
there are n·2ⁿ⁻¹ (4 for two abilities, 12 for three) instead of 3ⁿ − 2ⁿ
(5, 19), because each law still names its rows. One law for each ability
needs the law stated over any mapping that misses the ability, which needs
mappings as data **[judged]**.

## 5. What a service looks like with A, B and C

The guide's sign-in service with a route that reads the clock added,
proved whole through `Http.Routes.everyRespond`
(signing-in-with-clock.sw.txt), and the clock-and-bytes service of
`examples/accept/sql-keeps-entropy.sw` (own-runner.sw.txt) **[measured]**.
The service writes, once:

```
--| A handler of this service with its clock and its random bytes answered.
def handled (now: Instant) (source: Entropy.Source)
    (service: () → {Throw ApiError, Fail, Clock, Entropy, Sql Shop} a) (): {Throw ApiError, Fail, Sql Shop} a :=
  Clock.fixed now (() => Entropy.given source service)

--| What came of it, for a statement.
def ran (now: Instant) (source: Entropy.Source)
    (service: () → {Throw ApiError, Fail, Clock, Entropy, Sql Shop} a): () → {Sql Shop} Result (Result a ApiError) Text :=
  Sql.outcome (handled now source service)

--| A handler that neither reads the clock nor draws is run as it is.
theorem unused ∀ (now: Instant) (source: Entropy.Source) (service: () → {Throw ApiError, Fail, Sql Shop} a):
    handled now source (() => service ()) () = service () :=
  passes (s c => handled now source c ()) _ (s x => byComputing) (s o rest => cases) () (service ())

--| So what was proved of it with `Sql.outcome` holds in this service.
theorem keptHere ∀ [rule: Shop → Prop] [shop: Shop] [way: Sql.Way] [now: Instant] [source: Entropy.Source]
    [service: () → {Throw ApiError, Fail, Sql Shop} a] (kept: Sql.keeps rule shop way (Sql.outcome service)):
    Sql.keeps rule shop way (ran now source (() => service ())) :=
  rewrite unused now source service then kept
```

and its theorem is the one it has today, with `ran now source` for
`Sql.outcomeFrom source` and `keptHere` for `Sql.keepsWithEntropy`:

```
theorem everyRequestKeeps ∀ (shop: Shop) (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (request: Request) (before: shop.Homed):
    Sql.keeps Shop.Homed shop way (ran now source (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Clock, Entropy, Sql Shop, Fail, Throw ApiError} Response := () => answer ()
      Sql.keeps Shop.Homed shop way (ran now source service))
    before
    (allowed => before)
    (
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.onKeeps _ _ _ _ _ (new => signUpKeeps shop way now source new before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (new => keptHere (bookedKeeps shop way request new before)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => keptHere (shownKeeps shop way request id before)) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )
```

`passes` is B's law, copied into the file for the probe.

Handlers proved by computing say `ran now source (…)` and keep their proofs
(A); one proved with `Sql.outcome` is carried by `keptHere` (C). No
library law names a combination. The sign-in service as it is today needs
nothing but A:
its two `Sql.keepsWithEntropy` go, and `bookedKeeps` and `shownKeeps` take
`source` **[measured, signing-in-direct.sw.txt]**.

Not covered, and not tried: a handler that reads the clock, proved by a
library law about `Sql.outcomeAt` (`Sql.StepsWithClock.keeps`, for loops),
in a service that draws too. Today `keepsAtWithEntropy` carries it. With C
it needs `Sql.outcomeAt` to handle the clock inside `Sql.outcome`, as
`outcomeFrom` handles the source, so that the two agree by computing; that
changes a definition the `StepsWithClock` proofs are about **[judged]**.

## 6. Recommendation

**Not the kernel, not now.** F is the only option that makes the cause go
away, and it costs several lanes and a review to turn 19 laws into 12. A
and C make the number of library laws for a new ability zero.

1. **Do B now**, a small Sonnet lane: `Effect.passes` and `passesInto` into
   `Effect/Laws.sw`, the three inductions of `KeepsWithEntropy.sw` proved
   with them. Removes 101 lines for about 40 added (two laws with their
   docs, three proofs) **[measured in scratch; the std edit itself not
   made]**. A user notices nothing.
2. **Freeze the pairs.** The eight laws stay; no third ability gets
   `outcome…` functions or pair laws in the library. A service with
   anything beyond the clock and random bytes writes its own run (C), which
   the HTTP client's paper already has it do for the ability that stands
   for the other service (http-client.md §14). The guide's chapter 15 gets
   a section for it when that ability arrives. A user of such a service
   notices 14 more lines, once, instead of choosing among laws.
3. **Teach A in the guide now**: a handler's theorem may say the service's
   own run, and then needs no law. One paragraph; the sign-in example can
   stay as it is.
4. **Not worth doing before a third ability:** C's library side (a nicer
   face for the `passes` line), and the `outcomeAt` change of §5.

What this removes today: about 60 lines net (1). What it avoids: for a third
ability, 14 new pairs, each twice, and 4 more `outcome…` functions.

## 7. Open questions

For Matt:

- **A third ability: the service's own run, or more library laws?** With
  an HTTP client (or any ability of the user's), should the guide teach the
  service to define its own run and its one small law (14 lines, §5), with
  nothing added to the library, or should the library grow names for each
  combination as it has for the clock and random bytes? **Recommended: the
  service's own run.** The library can't name a combination with a user's
  ability in it anyway.
- **Moves that join in the kernel: leave it?** **Recommended: leave it**,
  and look again only if proofs start to fail on moves outside this family
  of laws (a lemma about a function used through a third row).

Not his, noted for the tickets:

- `passes`'s instance line reads badly (`(s x => byComputing) (s o rest =>
  cases) ()`); implicit arguments or a named form would help.
- The refusal "computing both sides gives `c ()` and `c ()`" should show the
  moves when the two sides print alike.
- `Effect.translateTwice` is true and absent; it is of no use alone (§2,
  half 2).

## 8. A worker that logs (SW-8718)

*Added 26 December 2026, after trial 12. Nothing in the library's laws was
changed. Probes: [laws-across-abilities/](laws-across-abilities/),
`worker-that-logs.sw.txt` and `open-worker.sw.txt`, with the compiler of
batch 81.*

A worker that performs `Emit Text` for its log,
`{Client, Clock, Sql Desk, Emit Text, Fail}`, doesn't fit `Sql.WorkerSteps`,
whose row is `{Client, Clock, Sql db, Fail}`. What works today:

- **No loop:** throw the log away, `Emit.forEach (_ => ()) (() => work ())`.
  The statement is then accepted, and the proof is the one without a log
  **[measured, `quietSteps`]**: the handler computes on a program that is
  known.
- **A loop:** no. `Sql.WorkerSteps.forEach` is about `xs.forEach f`, and the
  goal is about `Emit.forEach (_ => ()) (() => xs.forEach f)`. The two are
  equal, but only by induction **[measured, `loopSteps`, refused]**.

**Can the laws take any other abilities, statements unchanged?** The
definition can: `prog: () → {Client, Clock, Sql db, Fail | e} a`, passed on
to `Sql.StepsWithClock`, which has such an `e` already and follows the
program whatever the other abilities answer. So can the law for a call,
since the part that calls is in a row of its own **[measured,
`openCallFrom`]**. Two things stop the rest:

1. **`bind` is an induction over the first part, whose row then ends in `e`.**
   `match reify` takes a closed row only. All the laws for loops rest on
   `bind`.
2. **Using it.** For a program in `{Client, Clock, Sql db, Fail, Emit Text}`
   the checker doesn't work out `e`, and a program can't write a row as an
   argument **[measured, `logging`, `E-UNSOLVED` and `E-ABILITY`]**.
   *(SW-8727, 27 December 2026: the checker works out `e` now, so `logging`
   checks. A row still can't be written as an argument.)*

**What a general law needs.** One of:

- *G1, `bind` by induction on the computation itself*, as `Effect/Laws.sw`
  has it, and not on `reify`: one case for the row's own operations, each as
  now, and one for "an operation of `e`", where the step's proof is already a
  function of the answer. About 90 lines are rewritten, and today's
  statements are the case of an empty `e` **[judged]**. It needs 2 above
  mended in the elaborator to be of use.
- *G2, one law for a handler that keeps no state*:
  `quiet (() => next (first ())) = quiet (() => next (quiet first))` for
  `quiet := Emit.forEach (_ => ())`. With it, `Sql.WorkerSteps.bind` applies
  under the handler, and each loop law follows from `bind` as it does now. It
  is an induction for each closed row, so it is one more family of laws,
  which §6 advises against **[judged]**.

**Recommendation:** neither yet. The guide's chapter 16 now says, before the
worker, to return the lines, and `Sql.WorkerSteps`' doc says both ways. If a
second program wants an ability of its own in a worker, G1.

## 9. The names a prover chooses from (SW-8788)

*Added 27 December 2026, after trial 15, whose newcomer lost most of 16
minutes looking for the law of a handler that reads the clock and ends with
its transaction. Checked with the compiler of batch 88.*

The laws about `Sql.keeps` of a handler, by what the theorem is about and
what one has:

| The theorem is about | More follows the transaction | A route writes the answer | A proof about `Sql.outcome` | A proof about `Sql.outcomeAt` |
|---|---|---|---|---|
| `Sql.outcome` | `keepsThenSteps` | `keepsMapAnswer` | | |
| `Sql.outcomeAt` | `keepsThenStepsAt` | `keepsMapAnswerAt` | `keepsWithClock` | |
| `Sql.outcomeCalling` | `keepsThenCalling`, `…NoClock` | `keepsMapAnswerCalling`, **`…NoClock`**, new | `keepsWithCalls`, `…NoClock` | **`keepsAtWithCalls`**, new |
| `Sql.workerOutcome` | `keepsThenWorking`, `…NoClock` | none | none | none |

**Two went.** `keepsThenCallingAt` and `keepsThenWorkingAt` were for a handler
that asks the time first and gives it to its transaction. That is no case of
its own: with the clock stopped at `now` the read is computed away, and
`keepsThenCalling [next := …]`, given the proof of the transaction at `now`,
is accepted for such a handler as it is. `keepsThenStepsAt` stays, since it is
about another run, and no longer asks that the clock be read first.

**What still comes twice, and why.** Each `NoClock` law is the law beside it
for a program whose own row lacks `Clock`. Such a program is moved into the
row of the run as a whole, `translate m (bind first next)`, and the law is
about `bind (translate m₁ first) next`. For a `first` that isn't known these
are equal by induction and not by computing. It is the cause of §2, with a
sequence in place of a second move. So one law can't be both without one of:

- *in the kernel*, F of §4, with one rule more: a move of a sequence is the
  sequence of the moves. The rule is provable (`Effect.translateBind`, in the
  library since this ticket), and has the others' cost;
- *in the laws*, G1 of §8, a row that ends in `e`. The `Clock` would be part
  of `e` where a handler has it. That is the cheaper of the two, and would
  also serve a worker that logs. The inductions are then over the computation
  and not over `reify`.

Neither is proposed now: the seven `NoClock` names are one rule to learn, which
chapter 16 states under its table. **What would help more, and costs less,** is
the note of SW-8749, "`X` is the law that fits here". It is given where the
*argument* doesn't fit a law. In trial 15, and wherever `NoClock` is missing,
it is the law's *conclusion* that doesn't fit the goal, and the compiler could
try the siblings there in the same way.

**A loop over a named function** is the same thing once more.
`jobs.forEach note`, with a `note` that only uses the database, is a loop in
`note`'s row that is moved as a whole; `jobs.forEach (job => note job)` is a
loop in the program's row. The laws are about the second. Since SW-8873 they can
be used for the first too: the compiler moves the loop by a proved equation where
a law doesn't fit ([SW-8873-moved-loops.md](../reviews/SW-8873-moved-loops.md)).

## 10. One law of each kind (SW-8783)

*Added 27 December 2026.* [one-law-of-each-kind.md](one-law-of-each-kind.md)
counts the families, and has a design with which one law serves every set of
abilities, without a change to the kernel: every handler is run in one wide
row, and the laws are about any move into it.
