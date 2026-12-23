# Handlers beside other abilities: `State` with `Fail`, `IO` and `Partial` compiled as plain code (SW-7545)

23 December 2026, Fable, a paper lane with probes: no compiler was built
and no code changed. It follows
[the SW-7542 diagnosis](../reviews/SW-7542-slow-state-loops.md) (fix 3) and
its review, and extends [handler-removal.md](handler-removal.md), whose
§3.1 left open rows out "until a real program wants one".
`bench/compare/unionfind` is that program.

Labels: **[measured]** is instructions retired, native code with
`--optimize`, on SW-7542's compiler (`State` alone already removed) on 23
Dec; a step's cost is (201,000 steps − 1,000 steps) / 200,000 by
[open-row-handlers/measure.sh](open-row-handlers/measure.sh). **[hand]** is
measured on a hand-written stand-in for the code a stage should produce
(the probes, [open-row-handlers/](open-row-handlers/README.md)).
**[read]** is from the code or an IR dump, **[web]** from a cited source,
**[estimated]** a guess with its reason. Cycles were not measured.

## 0. The half page

**The problem.** A loop that keeps a `State` runs as a plain loop only when
`State` is the one ability in its row. Add `Fail`, `IO`, `Partial` or a
second state, and every step goes through the run-time machinery: 10,000 to
20,000 instructions where the plain loop takes 183. On union-find that is
105.7 G instructions against 3.3 G for the same program with the array
passed by hand **[measured, 200,000 nodes]**.

**The change.** Handler removal already compiles code under one handler
into plain code that returns "finished, with this state" or "stopped by
this operation". This note extends it in five steps, each a rule about
what the *other* abilities in the row may do to the plain code:

1. **An operation that can never be resumed is an early return.**
   `Fail.stop` answers `Empty`, so no handler can continue after it. A row
   whose other operations are all like that is as good as closed: the
   plain code returns the operation, and the code around the handler
   performs it. This is `State` with `Fail`, and union-find.
2. **A catch (`Fail.toResult`) inside such code is a `match`** on that
   early return.
3. **`Partial` in the row** makes the plain code count its recursive calls,
   as `Partial` code alone already does.
4. **Any other operation** (`IO`, an ability whose handler is out of
   sight) leaves the plain code as "paused here, with this left to do",
   and today's runtime carries on from there. The loop is fast between
   such operations; each one costs about what it costs today.
5. **Several known handlers nested** (two states) share one set of plain
   code with one argument per state.

Results, messages, the order of effects, kernel terms, hashes and proofs
don't change. Whatever the compiler can't see (a function kept in a data
structure, a handler that resumes twice) still runs by today's route, from
the middle of the plain code.

**What it should do**, in instructions a step (union-find: in all, at
200,000 nodes):

| Shape | Today | With stage 1 | End state | Plain twin |
|---|---:|---:|---:|---:|
| `State` with `Fail` (`state-fail`) | 20,722 | 218 **[hand]** | 218 | 183 |
| **union-find** | 105.7 G | 2.7 G **[hand]** | 2.7 G | 3.3 G |
| `State` outside, one catch around the loop | 15,663 | 15,663 | 213 **[hand]**, stage 2 | 183 |
| `State` outside, a catch each step | 19,073 | 19,073 | 392 **[hand]**, stage 2 | not written |
| `State` with `Partial` | 16,274 | 16,274 | 184 **[hand]**, stage 3 | 184 |
| `State` with `IO`, nothing printed | 10,717 | 10,717 | 185 **[hand]**, stage 4 | 746 (see finding 1) |
| Two states | 20,273 | 20,273 | 294 **[hand]**, stage 5 | 183 |
| `Each` (nqueens) | 29 times a hand-written search | the same | the same: not covered (§5) | |

Union-find should go from 65 times Lean's cycles to about the plain
twin's 1.7 **[estimated: the stand-in takes 0.84 of the plain twin's
instructions]**.

**The answer to the ticket's question.** "`Fail.stop` leaves as an early
return" is the right first step and stays in the end state: it is the one
case where an operation passing outwards needs nothing saved, so it
produces smaller and faster code than the general rule (stage 4) ever
will. Koka and Lean treat it the same way (§4). It doesn't by itself reach
`IO`, `Partial` or two states; those are stages 3 to 5.

**Past sketches overpredicted.** The figures marked **[hand]** come from
real compiled code, but for an ability I wrote to stand in for two
handlers at once. What would show the prediction false is in §6.

## 1. Where the time goes today, and what the pass can know

At a row with something else in it, `Std.State.run` runs as the generic
function with its row passed as two run-time values, `Effect.Divergence`
(`Total` or `MayDiverge`) and `Effect.Effects` (`Empty` or `Ops`)
**[read, from `STITCHWORT_DUMP_IR=run`]**. Each clause builds a closure
holding the state and a suspended resumption, chosen by matching on those
two values. So:

- The IR doesn't know *which* abilities are in the row, only "none", "some"
  and "may diverge". Stage 1's condition (every other operation answers
  `Empty`) has to be recorded by the lowering, which still has the types.
- There are only three copies of a row-generic handler to make: `Empty`
  (made today, `Fail.toResult[empty]`, and all that handler removal reads),
  `Total` with `Ops` (stages 1, 2, 4, 5), and `MayDiverge` (stage 3).
- With `STITCHWORT_DIRECT_RESIDUALS` set, the pass says of `state-fail`:
  "handler left in Probe.go: it has no state, or its row isn't known to be
  closed" **[measured]**.

One more figure belongs here. Code at `{IO}` with no handler in sight, the
state passed by hand, costs 746 a step, not 183
(`open-row-handlers/io-plain.sw`) **[measured]**: every step builds a
closure before testing whether it's needed (SW-7583). That is finding 1, and the reason the table's `IO` row ends below
its "plain twin".

## 2. The design

The words are handler-removal.md's (§2.2 to §2.4): a *convention* is a
handler in view; `Direct_C(c, s)` runs computation `c` under it from state
`s` and gives `Done(v, s′)` or `Raised(o, s′)`; a *twin* is a function's
copy that computes it; the *residual fold* is today's runtime computing the
same thing for whatever no rule covers.

Today a convention must be at the closed row, because only there is
`Direct_C(c, s)` a value. At an open row it is a computation: it may
perform an outer operation first. The design is the list of cases in
which it is a value after all, or nearly.

### 2.1 Failure rows (stage 1)

Call an operation *final* if its answer type is `Empty`. No handler can
resume it: there is no value to resume with, and the kernel has checked
that. Call a row a *failure row* if every operation of every ability in it
is final. `{Fail}` is one; `{Each}` isn't (`fork` answers a `Bool`).

**At a failure row a computation is a value: its result, or the first
operation it performs.** Nothing after that operation can run. So:

- **A handler at a failure row qualifies as a convention** exactly as at
  the closed row. `Direct_C(c, s)` gains no new case: an outer final
  operation `o` is `Raised(o, s)`, like one of the handler's own clauses
  that never resumes.
- **In a twin**, `Call(R(o), k)` for an outer operation is `Raised(o, s)`,
  with `o` renamed for the outer row (what `%EffectTranslate` does at run
  time).
- **At the handle site**, `Raised` of an outer operation becomes
  `Call(o, done-k)` in the code around: the operation is performed there,
  once, by today's route. The state is dropped, which is the handlers'
  nesting: the state handler was inside the one that catches `o`, and a
  handler doesn't see operations that pass it.
- **The residual fold** is today's open-row fold of `c` with the altered
  return and abort lambdas, as now, under a new primitive that plays
  `%EffectRunPure`'s part at a failure row: it runs the tree and answers
  the result, or `Raised(o, …)` for the first outer operation it meets
  instead of trapping. So the fallback stays local and nothing is refused,
  as in handler-removal.md §2.3.

The parts to build are the four of SW-7542's fix 3, sharpened:

1. Lowering marks each handle site whose remaining row is a failure row
   (it has the row's type; the IR has only `Ops`), and each final
   operation's constructor.
2. `fusion.rs` makes the state fold for the `Total`, `Ops` copy of a
   row-generic handler, as it does for the `Empty` copy.
3. `T` reads through `%EffectTranslate`.
4. `site` accepts the marked form; the site's `match` gets the arm above.

### 2.2 A catch inside (stage 2)

`Fail.toResult (() => body)` inside a twin of convention `C` is
handler-removal.md §2.8's *transparent* inner handler: it forwards `C`'s
operations and catches one that is final. The rule exists (`optionalFrom`
and `attemptFrom` use it): `match T(body, s) { Done(v, s₁) => Done(Ok v,
s₁); Raised(stop m, s₁) => Done(Err m, s₁); r => r }`. The state `s₁` at
the failure is kept, which is the nesting again: `State` is outside the
catch. What is missing is reading std's row-generic `Fail.toResult` in its
`Ops` copy, the same work as part 2 above, and `toResult` on its own at a
failure or closed row as a convention without a state (handler-removal.md's
stage 4, "twin first").

**Built (SW-7581), with two differences.** The catch is read at the handle
site's own code and in twins, in whichever copy the optimiser left there
(std's is usually inlined; kept as a call, its twin has the catch in it),
so no `Ops` copy is made for it. And it is not §2.8's rule widened but its
neighbour: the catch's ability isn't the convention's, so code under it
gets a view of the larger row
([handler-removal.md](handler-removal.md) §2.8, "Built (SW-7581)"). It
goes by the handler's shape: any handler whose own clauses never resume
and which passes the rest on, std's or a program's.

**Not built: `toResult` alone as a convention.** At the closed row or a
failure row with no state handler around, a catch is still a fold on the
runtime ("it has no state"). It doesn't follow from the above: there is
no handle site to start direct code from. It needs a convention without a
state (a handle site that is `%EffectRunPure` of a plain fold, or the fold
at a failure row; twins with no state parameter, or a unit one), which is
handler-removal.md's stage 4.

### 2.3 `Partial` in the row (stage 3)

`{Partial}` recursion is already compiled as ordinary recursion with a
tick before each recursive call (SW-7245). A handler at `{Partial}`, or at
a failure row with `Partial`, qualifies as in 2.1 with twins that also
tick (handler-removal.md §6 planned this as its stage 4). Two things
differ from the total case:

- Such twins aren't total, so *when* they run is observable. A handle
  site may be rewritten only where its computation is run at once, and
  the twins follow SW-7245's rule (not sent back through the optimiser as
  if pure; every tick bound by a `let`).
- The step limit must be reached at the same call as today (§3).

**Built (SW-7582), and larger than this section supposed.** A handler
around partial code isn't the fold the total stages read: it is a `Delay`
the runner steps, `bindD(foldD(ret, dispatch, c), λgo. go s0)`, with no
fused form, and `State.run` meets it only in its generic code, its row a
run-time value. So the pass reads the call with the row's constants taken,
recognises that shape, and writes the two clauses in the form a convention
is read from; after that stages 1 and 2's rules apply, with the `Delay`
forms beside the `Comp` ones (`crates/rt/src/direct/handlers/partial.rs`,
and "Around code that may not finish" in `handlers.rs`). A recursion
request is `%tick()` and a call of the group body's twin, the site's code
goes in a function the runner steps (so it runs when the site's value did),
and the twins are kept from the optimiser as SW-7245's are.

It is *all or nothing*: nothing can run a partial computation to its end
from inside a twin, so there is no residual fold, and a handle site is
rewritten only when every operation under it is answered in place or
caught and every function applied under it is known. Left to the runner as
before, and worth a stage of their own:

- a failure that leaves the handler (`Fail.toResult` *outside* a `State`
  at `{Fail, Partial}`), and any other ability's operation under it;
- a recursive call *inside* a catch (the catch is a level of the
  recursion); a catch each step with the recursion outside it is built;
- a function value applied under the handler that isn't known where it is
  applied (total code has direct entries for this; they fall back to a
  fold);
- a clause that does more than resume last or never.

Measured: `State` with `Partial` 16,233 to 188 instructions a step against
184 by hand; the figures are in the performance log.

### 2.4 Any other operation: pause into today's runtime (stage 4)

For an outer operation that may be resumed (`IO.print`, a state whose
handler is out of sight, `Each.fork`), the result of direct code gets a
third case:

```text
Out(c′)    -- c′ is a computation at the outer row that gives a Step when run
```

- In a twin, `Call(R(o), k)` is `Out(%EffectBind(Call(o, done-k), λx.
  unwrap(rest(x, s))))`, where `rest` is the direct code for what follows,
  lifted to a function, and `unwrap` turns a `Step` back into a
  computation (`Done` and `Raised` are returned as they are; `Out(c)` is
  `c`).
- `bind`'s rule gets one arm: `Out(c′) => Out(%EffectBind(c′, λstep. unwrap
  (continue(step))))`, with the code after the `match` lifted so both arms
  call it.
- The handle site runs `c′` by today's runtime and finishes with the
  `Step` it gives.

So a pending call is turned into a node of today's tree at most once, when
an operation first passes it; after that the runtime's own flat queue holds
it. The cost is one closure and one `bind` per pending call per pause, not
per operation per depth: the quadratic cost handler-removal.md §3.1 feared
from Koka's scheme comes from running resumed code inside the rebuilt
native frames, which this doesn't do **[inferred; Koka's scheme read from
its source, §4]**. A loop that pauses every step runs at about today's
speed; one that pauses rarely runs at the plain loop's.

A handler that resumes the outer operation twice is safe: the paused code
is a closure over the state, a value like any other. Final operations keep
stage 1's rule even here, since `Raised` builds nothing.

### 2.5 Several known handlers (stage 5)

Where a handle site is itself inside a twin, or directly inside another
site, and both handlers qualify, the inner computation gets twins for the
*pair*: one state argument each, and `Raised` carrying both states. The
catching site keeps the states of the handlers outside it and drops those
inside. Twins are then keyed by the list of conventions, and the existing
allowance bounds them. Without this stage the inner handler's code is
direct and the outer one's operations pause (stage 4) or keep today's
route; with it, `two-states` is one loop.

### 2.6 What this is not

It is not a new calling convention for effectful code, and not evidence
passed at run time. A function whose handler the compiler can't see (kept
in a record, reached through a partial application `entry` doesn't find,
past the size allowance) runs by today's route, as now.

## 3. What must hold

| Requirement | How |
|---|---|
| Results and messages | Each rule replaces one way of computing `Direct_C` by another (handler-removal.md §5). The new facts used are: a final operation is never resumed (typing), and a handler doesn't act on operations it doesn't handle. |
| Order of effects; state kept or lost by nesting | `Raised(o, s)` and `Out` leave at the point of the operation, so nothing after it has run. `Raised` carries the state as it was then. A catching site inside the state handler (2.2) continues with it: kept. A site outside (2.1) is given no state: lost. |
| Proofs, terms, hashes | Untouched: the pass is after the kernel. Stage 1's marks are made in lowering from types the elaborator already has. If the mark needs the elaborator to pass the row's kind differently in std core's `Effect`, terms and hashes change, and that is a design point for the stage 1 lane to report before building, not to decide. |
| Step limit | Total twins don't count steps, as today's don't. On the machine a limit is reached later, never sooner (as compiled-handler-dispatch.md §0). Stage 3's twins tick once per recursive call, as SW-7245's do: the limit must stop the same call. |
| Depth limit | Changes, and newly reaches these programs: a handled recursion that isn't a tail call gets the ordinary limit (16 million calls natively, 2 million on the machine) in place of the heap's. Parsers and `State` alone already have this (handler-removal.md Q1; SW-7542). |
| Arrays in the state updated in place | In twins the state is an argument, used once: `uf-one` runs 200,000 nodes in 2.7 G, which it couldn't with a copy a step **[hand]**. Across a stage 4 pause the state sits in a closure; whether its next change is in place depends on [state-in-place-open-row.md](state-in-place-open-row.md)'s stage 2. A test, below. |
| Compile time and code size | Each stage adds twins only for functions under a newly qualifying handler, within the pass's existing allowance. Stage 4 lifts each continuation once and calls it from two arms, so a twin grows by its `Out` arms only. Stage 5 multiplies twins by the handler lists that reach a function; the allowance is the bound, and review finding 3's rule (no twin that starts more residual folds than it answers) applies unchanged. |
| A function not statically known | The residual fold, from the state at that point. |
| The machine | Runs the pass's output, so it gains the same. |
| JavaScript | Doesn't run this pass: unchanged, by its own route, with the same results. |

## 4. What was compared, and what other systems do

**(a) Today's twins extended to a known set of handlers, each other
ability classified.** This is the design above: final (stage 1), divergence
(3), anything resumable (4), a second known handler (5). It reuses the
pass, its fallback and its tests, and the first stage is small.

**(b) Evidence passing, or option B.** Declined.

- [Option B](effect-runtime-option-b.md) keeps the run-time route and makes
  it a loop. Its own bound is 31% on `bump`; the gap here is 100 times.
- Evidence passing proper would compile every effectful function to take
  its handlers as run-time arguments, an operation being an indirect call
  of a clause. That gives one middling speed everywhere with no cliff, but
  never the plain loop: the clause can't be inlined, and the state can't
  live in a register. Koka, whose design it is, still finds the handler by
  a search at run time when rows differ: its library's `evv-index` is
  commented "(dynamically) find evidence insertion/deletion index in the
  evidence vector", and I found no specialisation for a known handler
  **[web: [hnd.kk](https://raw.githubusercontent.com/koka-lang/koka/master/lib/std/core/hnd.kk)]**.
  It would also need a second copy of every effectful function, as twins
  do.
- What Koka does confirm is stage 1. Its clause for an operation that
  never resumes is `yield-to-final`, commented "clause that never resumes
  (e.g. an exception handler)", and its runtime's `kk_yield_extend` has
  "ignore extension if never resuming": the callers return one by one and
  no continuation is built **[web: hnd.kk, and
  [hnd.c](https://raw.githubusercontent.com/koka-lang/koka/master/lib/std/core/inline/hnd.c)]**.
  That is `Raised`. For operations that do resume it extends a
  continuation in each caller ("if yielding() then yield-extend(next) else
  next(x)"), which is stage 4's `Out`.

**(c) Specialising by handler, as Lean does by monad.** Twins *are* this,
one handler at a time; stage 5 is its general form. Lean gets its speed by
inlining each transformer's `bind`: `StateT.bind` and `ExceptT.bind` are
`@[always_inline, inline]` **[web:
[State.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Control/State.lean),
[Except.lean](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Control/Except.lean)]**.
The result for state inside an exception monad is a function from the
state to "value and state, or error", and for the other nesting "state,
and value or error": the same two shapes as `Raised` without and with its
state. Lean's documentation gives the same rule for what a failure does to
the state: for `StateT σ (ExceptT ε Id)` "throwing an exception 'rolls
back' the state", for `ExceptT ε (StateT σ Id)` "modifications to the state
persist" **[web:
[Functional Programming in Lean](https://lean-lang.org/functional_programming_in_lean/Monad-Transformers/Ordering-Monad-Transformers/)]**.
Doing all of (c) at once, a whole program specialised to its stack of
handlers down to `main`, is where Effekt went and came back from: its
handlers were "specialized to the stack shape they are used in", which
needs the shape to be static, and "we dropped the whole pipeline"
**[web: [effekt-lang.org/evolution](https://effekt-lang.org/evolution)]**.
Stage 5 is the bounded version: pairs and triples that are in view, with
today's route for the rest.

**OCaml** settles one thing: it kept exceptions as a separate, cheaper
mechanism beside its effect handlers ("we retain the linked exception
handler frame implementation of stock OCaml"), and does no static handler
optimisation **[web: [Retrofitting effect handlers onto
OCaml](https://arxiv.org/html/2104.00250v1) §5.1]**. A mature runtime
still treats "never resumed" as its own case.

**Eff** (Karachalias and others, OOPSLA 2021) reports that source rewrites
with function specialisation narrow the gap to hand-written code "in some
cases even closed" **[web: the abstract,
[DOI 10.1145/3485479](https://doi.org/10.1145/3485479)]**; the full paper
couldn't be read, so where it fails is not verified.

**Rejected:**

- *Only the special case, no general rule.* Stage 1 alone leaves `IO`,
  `Partial` and two states at 10,000 to 20,000.
- *Only the general rule (stage 4), no special case.* It would cover
  `Fail`, but every twin would carry continuation code for a failure that
  needs none, and a failure would build a closure per pending call.
- *A root convention first* (the runtime's own answering of `IO` as a
  handler in view, so `main`'s whole call tree is direct). It may be worth
  more than stage 4 (finding 1), but it is a different project: it twins
  every effectful function in the program, not the ones under a handler.
- *Twins with a continuation argument* for handlers that resume twice: §5.

## 5. `Each`

`Each.fork` is resumed once per choice, so none of the stages removes
`Each.collect`: nqueens stays at 29 times a hand-written search. What the
stages do give: a `State` or a catch *inside* an `Each` (stage 4: `fork`
pauses the direct code, and each branch re-enters it with its own state),
and `Each.stop`, which is final. Removing `Each.collect` itself needs
twins that take "the rest" as an argument and call it once per choice
(Eff's rule in its general form), which handler-removal.md §3 left out on
purpose because it builds a closure per pending call. It is a separate
question with its own twin to write first; nothing here depends on it or
gets in its way.

## 6. Stages

Each is useful alone. Sizes are estimates in agent time, not from a map of
the code: stage 1's brief starts with one.

| Stage | What becomes plain code | Gain | Size, model | Risk | Stop line |
|---|---|---|---|---|---|
| 1. Failure rows | `State` (any state handler) with `Fail` beside it, `State` inside | `state-fail` 20,722 to 218; union-find 105.7 G to 2.7 G **[hand]** | 90 min, Opus | medium: the failure-row mark is what makes it sound | `state-fail` above 2,000, or union-find above 3 times its plain twin: stop and report |
| 2. Catches | `Fail.toResult` inside a twin; `toResult` alone as a convention | one catch 15,663 to 213; a catch a step 19,073 to 392 **[hand]** | 60 min, Opus | low: the rule exists for `Parse` | a catch a step above 2,000 |
| 3. `Partial` (built, SW-7582: §2.3) | a qualifying handler at a row with `Partial` | 16,274 to 184 **[hand]** | 90 min, Opus | medium: ticks and the moment a twin runs are observable | the step limit stops a different call than today's in any test: stop, don't adjust the test |
| 4. Pause | `State` with `IO`, or with an ability handled out of sight | 10,717 to 185 when nothing is printed **[hand]**; a loop that performs an outer operation every step: about today's cost **[estimated]** | 2 to 3 h, Opus, with a Fable review of the rule | high: new result case, continuations lifted, code size | any measured probe slower than today by 5%; twins' code more than 1.5 times stage 3's on expressions and scan |
| 5. Several handlers | two states; a state handler inside another's twin | 20,273 to 294 **[hand]** | 2 h, Opus | medium: code size | the allowance exhausted on a program in `bench/compare` |

**What would show the predictions false.**

- *Stage 1.* `uf-one` and `one-ability` are one handler with three kinds
  of clause; the real programs have two handlers and `%EffectTranslate`
  between them. If the pass can't see through that, `state-fail` stays
  near 20,000, and the stop line catches it. If `State.run` isn't inlined
  into a large program, the site is inside its `Ops` copy and the body is
  an unknown function reached by a direct entry: slower than 218
  **[estimated; SW-7542 §6 has the same doubt]**. The check is union-find
  itself, not the loop.
- *Stage 2.* 392 was measured with a catch I wrote as a forwarding
  handler; std's is row-generic. Same check.
- *Stage 4.* 185 is a loop that never pauses. The case that would
  embarrass it is a pause every step, which I didn't write by hand: the
  check is `state-io` changed to print every step, before and after, which
  must not be slower.
- *Stage 5.* 294 keeps the two states in a pair, built each step; separate
  arguments should do better, not worse.

## 7. Tests that would catch a wrong order of effects

All with `agrees` in `crates/native/tests/it/handler_direct.rs` (the
reference runner, then the machine and native code with the pass on and
off), each asserting twins were made so it fails before its stage. The
effect fuzzer should also learn to put `Fail` beside its state handlers.

1. **Kept and lost.** `State.run 0 (() => Fail.toResult (() => (State.put
   1; Fail.fail "x")))` gives state 1 and `Err`; `Fail.toResult (() =>
   State.run 0 (…))` gives `Err` alone. Both inside a second, outer
   `State` whose value is changed before the failure and printed after.
2. **Nothing after the failure runs.** `put 1; fail; put 2` under a catch
   inside `State`: 1. The same with the failure at the bottom of a
   recursion that isn't a tail call, each level doing a `modify` after its
   call: none of those happens.
3. **Which failure.** Two `Fail.need`s, one in an operation's argument:
   the message is the first one's in evaluation order.
4. **The outer handler acts once.** A user's ability with one final
   operation whose handler prints in its clause: printed once, after
   everything printed before the failure and before anything after the
   handler.
5. **Failure from code the pass can't see.** The failing function comes
   from a list, and from a record: the residual fold's `Raised` gives the
   same result.
6. **A loop that keeps going.** A catch each step, failing on some steps:
   the state counts every step, and the results list has the `Err`s in
   place.
7. **A row that isn't a failure row is left alone** in stage 1: `State`
   with `Each` (both nestings: the state shared across branches, and
   separate in each) and `State` with a user's resumable ability give
   today's answers, with no twins.
8. **`IO` between changes** (stage 4): print the state before and after
   each `put`; the same under `IO.simulate`, a user's handler, not the
   root; an outer handler that resumes twice, the state forking with it.
9. **An array in the state** stays unique: the machine's count of array
   copies is 0 for union-find's loop (stage 1), and across an `IO`
   operation (stage 4, or the test records the copies if
   state-in-place-open-row.md's stage 2 isn't built).
10. **Limits.** A `?` hole is reached at the same place; the depth
    limit's message names the user's function; with `Partial` (stage 3)
    the step limit stops the same call.

## 8. Brief for a build lane: stage 1 (Opus)

> **Goal.** A state handler whose row holds only operations that can never
> be resumed (`Fail`) is removed like one at a closed row.
> `docs/reviews/SW-7542-probes/state-fail.sw` goes from 20,722
> instructions a step to 400 or less; `bench/compare/unionfind` at 200,000
> nodes from 105.7 G to 4 G or less. Stop and report if `state-fail` is
> above 2,000 or union-find above 3 times `unionfind-plain`.
>
> **Read.** `docs/proposals/open-row-handlers.md` §1, §2.1, §3 and §7;
> the module comment of `crates/rt/src/direct/handlers.rs`;
> `docs/reviews/SW-7542-slow-state-loops.md` fix 3 and its review.
>
> **Map first, before building** (15 min; report and stop if either
> answer is "it can't"): (1) dump `Std.State.run` and `Probe.go` for
> `state-fail.sw` (`STITCHWORT_DUMP_IR`) and say how lowering can mark a
> handle site whose remaining row has only operations answering `Empty`,
> and those operations' constructors, without changing kernel terms; if
> it needs a change to std core's `Effect`, stop: that is a decision.
> (2) Say what form fusion would give the `Total`, `Ops` copy of a
> row-generic state handler.
>
> **Change.** The four parts of §2.1: the marks; the state fold for the
> `Ops` copy; `T` reading through `%EffectTranslate`; `site` accepting the
> marked form, with `Raised` of an outer operation performed in the code
> around the site. The residual fold at a failure row answers `Raised` for
> the first outer operation. Bring the module comment and
> handler-removal.md §3.1 up to date; `STITCHWORT_DIRECT_RESIDUALS` names
> "its row holds an operation that may be resumed" as its own reason.
>
> **Not in scope.** `Fail.toResult` as a convention or inside a twin,
> `Partial`, `IO`, two states, captures.
>
> **Tests.** §7's 1 (the second nesting), 2, 3, 4, 5, 7 and 9, with
> `agrees`, each asserting twins. Run by name the existing tests SW-7542's
> brief lists. No whole binary.
>
> **Measure** SW-7542's probes and `open-row-handlers/` before and after
> with `measure.sh`, baseline by `task build:base`: none may get more
> than 2% slower. Performance-log entry, naming the depth limit's new
> reach and the prediction (218; 2.7 G) beside the result. For the
> verifier or Overmind: the effect fuzzer, expressions and scan.
>
> **Expected:** 90 min.

## 9. Decisions for Matt

- **Q1: build stage 1 (failure rows)? [rec: yes.]** It reopens
  handler-removal.md §3.1 and D3918, which waited for a real program;
  union-find is one, at 65 times Lean against 1.7 for its plain twin. The
  one user-visible change is the depth limit reaching `State`-with-`Fail`
  programs, as it already reaches parsers and `State` alone.
- **Q2: after stages 1 and 2, which next: `Partial` (stage 3), then pause
  (4), then several handlers (5)? [rec: stage 3, then stop and measure the
  roguelike and the benchmarks before 4 and 5.]** Stage 3 is the shape the
  roguelike's handlers have; 4 and 5 are the large ones, and no program in
  the repo is known to need them yet. Finding 1 may be worth more than
  stage 4.
- **Q3: a paper on handlers that resume several times (`Each`, nqueens)?
  [rec: not now.]** It is a different mechanism (§5) and only the
  benchmark pays.

## 10. Findings, and what wasn't settled

**Findings worth a ticket.**

1. Code at `{IO}` with no handler in view costs 746 instructions a step
   where the same loop without `IO` in its row costs 183
   (`open-row-handlers/io-plain.sw`). Every program's top level is such
   code. Answered by SW-7583 (docs/reviews/SW-7583-io-code.md): it is one missed
   pattern.
2. `STITCHWORT_DIRECT_RESIDUALS` still gives one line for three reasons
   ("it has no state, or its row isn't known to be closed"): review
   finding 4.
3. A handler with two state parameters isn't fused even at the empty row
   (option B's ticket 1); stage 5 would want it.
4. Building `bench/compare/unionfind` prints `W-ARRAY-COPY` ten times
   ("this `set` copies its array: it is a callback's parameter") for the
   functions given to `State.modify`. The run isn't quadratic, by today's
   route or in `uf-one`, so on native code the warning looks wrong there
   **[measured: the counts; not checked on the reference runner]**.

**Not settled.**

- How the failure-row mark reaches the IR (§1): the first step of the
  stage 1 brief. If it can't without changing std core's `Effect`, stage 1
  has a decision in it.
- Cycles, compile time and executable size: nothing was built.
- A pause every step (stage 4's worst case) was argued, not measured.
- Whether an array state stays in place across a stage 4 pause.
- The Koka, Effekt and Eff papers' full texts couldn't be read; what is
  cited is from source code, official pages and abstracts. No published
  figure for a state loop against a plain loop was found.
- The probes ran on SW-7542's compiler before its review's fixes.
