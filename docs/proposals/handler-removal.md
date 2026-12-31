# Handler removal: effectful code compiled as plain code when its handler is in view (SW-7247)

18 December 2026, Fable, a paper lane with three small probes. It follows
the compiled-speed rethink (`native-performance-rethink.md` §5.1) and
Matt's D4108 (18 Dec): the compiler may remove a handler it can see, for
any ability, as the main direction for compiled speed, if the hand
translation showed 3 times or better on both parsers. It did: 3.59 times
on expressions and 3.91 on scan, in instructions
(`docs/reviews/SW-7241-mechanical-twins.md`). D3446 and D4059, which
declined this in November as parser-specific, are reopened by D4108.

Every number is **[measured]** (with its source) or **[estimated]**. "The
twins" are the hand-written files in `docs/reviews/SW-7241-twins/`: the
two parser benchmarks with `Std.Parse`'s handlers removed by hand and
nothing else changed. They are this design's ground truth: the pass is
designed to produce what they are, and each stage is predicted from them.
The probes for this note are in §11.

## 0. The short version

- **The problem.** A parser written with `Std.Parse` takes 3.6 to 3.9
  times the instructions of the same parser with its handlers written
  out by hand **[measured, SW-7241]**. 72 to 74% of what the two parser
  benchmarks do is the run-time machinery that carries operations to
  their handler.
- **The change.** A new pass in the shared middle (after the optimiser,
  before reference counting; the machine and native code both run its
  output). Where a handler meets the computation it handles, the pass
  gives each function that computation calls a second copy, its *direct
  twin*, written for that handler: the handler's state is one more
  argument, an operation is a call of the handler's clause, an operation
  that never resumes (`stop`, `fatal`) is an early return, and "what to
  do next" is the next line. Kernel terms, hashes, proofs and the
  reference evaluator are untouched.
- **Nothing is refused and nothing needs proving safe.** Whatever the
  pass can't translate (a computation that arrives as a value, a handler
  that resumes later or twice) is run from inside the twin by today's
  runtime, with the same handler, starting from the current state. So
  the fallback is local: one untranslatable call costs what it costs
  today, and the code around it stays direct. There is no escape
  analysis to get wrong.
- **Effectful function values** (the hard part) get a second entry
  point. A closure made inside a twin carries both today's code and the
  twin of its body; a call of an unknown function inside a twin uses the
  second entry if the closure has one for this handler, and falls back
  to today's runtime if not. This is evidence passing (Koka) cut down to
  the one case that pays here, and it is exactly what the twins did by
  hand: their parsers stayed function values, called indirectly.
- **What it should do.** Stage 1, on expressions: 78.2 G instructions to
  26 G or less (3 times) **[estimated from the twin's 21.8 G]**; stop if
  above 52 G. Scan follows in stage 2: 50.8 G to 15.6 G or less. With
  SW-7248's `findAll` fix as well, scan goes from 50.8 G to about 2.4 G
  **[measured on the twins]**. Nothing else in the core ten moves until
  bridge, disk and matcher are measured (§9).
- **What changes for users.** Results never. Programs get faster. One
  edge moves the wrong way (Q1): a handled recursion that isn't a tail
  call, more than 16 million calls deep natively (2 million on the
  machine and in the playground),
  finishes today and would stop with "recursed more deeply than allowed"
  afterwards, as the same recursion without effects already does
  **[measured, §11]**.
- Three questions for Matt are in §10.

## 1. What exists, and what the pass reads

All **[read]** in the code on this branch, and **[measured]** where the
IR is quoted (probe `p.sw`, §11).

**The pipeline** (`crates/rt/src/lower.rs`, `lower_roots`): checked terms
are erased and lowered to the IR (`rt/ir.rs`); on the way, empty-row
variants are made (`specialise.rs`), state-passing handlers are
rewritten to jump (`fusion.rs`), and each handler's step becomes one
dispatch closure (`dispatch.rs`, compiled handler dispatch). Then
`optimize` (`opt.rs`: inlining, known constructors, and December's
specialiser, which copies a function for a known closure, partial
application or dictionary), then `sums`, `trmc`, `dead_params`, `reuse`,
then bytecode, which the machine interprets and Cranelift translates.

**What a handled computation looks like after `optimize`.** A small
state handler with one resuming and one aborting operation, inlined into
its caller by the optimiser:

```text
let v1 = %EffectRunPure(%EffectFoldStateComp(
  λ5(v0, v1) => %Nat.add(v0, v1),                       -- return value, state
  λ7 dispatch(v0, v1, v2, v3) =>                        -- operation, k, jump, state
    match v0: Effect.Plus {
      L(o: v4) => match v4: Probe.Counter {
        %bump(x: v5) => apply v2(v3, %Nat.add(v3, v5))  -- jump: resume with a value and a new state
        %quit => 0 }                                    -- never resumes
      R(o: v4) => …unreachable at the closed row… },
  Probe.sumUp(Cons(1, Cons(2, Cons(3, Nil))), 0)))      -- the handled computation: a known call
apply v1(0)                                             -- the initial state
```

and the function it calls builds a tree for the runtime to walk:

```text
fn Probe.sumUp(v0, v1) =
  match v0: List {
    Nil => Done(v1)
    Cons(head: v2, tail: v3) =>
      %EffectBind(Call(L(%bump(v2)), done-k), λ3[c0 = v3, c1 = v1](v0) =>
        if %Nat.leq(1000001, v0) then %EffectBind(Call(L(%quit(UnitValue)), done-k), λ0 …)
        else Probe.sumUp(c0, %Nat.add(c1, v0)))
  }
```

Everything the pass needs is in view in that form:

- the handler's clauses, one arm each, already sorted by the operation
  (the dispatch closure);
- which clauses resume as their last act, with what value and state (the
  `jump` applications fusion made), and which never resume;
- the computation, as a known call.

`rt/clauses.rs` already sorts every clause into **Forward** (`k (Op x)`:
passes the same operation outward), **Tail** (resumes once, last, on
every path that resumes), **Abort** (never resumes) and **General**
(anything else). Its census of 8 November **[measured,
operations-in-place.md §10]**: the parser benchmarks reach only
`runFrom` (6 Tail, 2 Abort), `optionalFrom` and `attemptFrom` (6
Forward, 2 Abort each); matcher adds `labelWholeFrom` (6 General, 2
Abort). AoC writes no handlers of its own. Across std: 37 handlers, 23
Forward, 7 Tail, 33 Abort and 57 General clauses, the General ones
mostly open-row state handlers (`IO.simulateWith`, `Terminal.toIO`) and
`Each.collect`.

**Why December's specialiser gave the parsers 0%.** It copies a function
for a known closure only when the function merely applies that closure.
In effectful code the closure is applied inside the continuation passed
to `%EffectBind`, which hides it: in the probe, `each [1, 2, 3] (x =>
…)` kept its generic call **[measured]**. In a direct twin the same
apply is an ordinary call on an ordinary line, so the specialiser's
rules apply to twins as they stand (stage 5).

## 2. The design

### 2.1 Where it runs

A new pass, `crates/rt/src/direct.rs`, run from `lower_roots` after
`optimize`: by then handlers written in a library (`Parse.runFrom`) have
been inlined to where their computation is, and the computation is a
known call or closure. It is the same module, the same translation and
the same twin naming as SW-7244's stage 1 (`{Partial}` recursion as
ordinary recursion, `partial-as-recursion.md` §3.2), which translates
`Delay` expressions; this pass translates `Comp` expressions for a
handler. Whichever lands first creates the module (§7).

Twins of code with no `Partial` in it are pure and total, like all other
IR, so they then go through `optimize` again (only the new and changed
bodies) and through `sums`, `trmc`, `dead_params` and `reuse` like any
function. That second run is where inlined clauses meet their callers
and where, later, December's specialiser copies twins for known
closures.

Not in the elaborator (it would change kernel terms, hashes and
`Std.Parse`'s proofs for nothing), and not in the code generator (the
machine and native code must run the same thing).

### 2.2 A convention, and the meaning of "direct"

A **convention** `C` is a handler in view at the closed row: the fold's
dispatch lambda and return lambda. Its *environment* is what the
dispatch closure captures (nothing, for `runFrom`); its *state* is the
state of a fused state handler (absent for a handler without one). The
convention is identified by its code (the dispatch lambda), not by where
it was started, so every `Parse.run` in a program shares one convention
and one set of twins.

`Direct_C(c, env, s)` is defined as: run computation `c` under handler
`C` with environment `env` from state `s`, and give one of

- `Done(v, s′)`: `c` returned `v`; every operation on the way was
  answered by a clause that resumed, leaving the state `s′`;
- `Raised(o, s′)`: `c` performed operation `o`, whose clause never
  resumes, when the state was `s′`; nothing after it ran;
- `Exit(r)`: a clause that resumes on some paths took a path that
  doesn't, with answer `r`.

A handler **qualifies** as a convention if it is at the closed row (the
fold is `%EffectFoldStateComp` under `%EffectRunPure`, for a handler
written for a closed row, or `%EffectFoldState`, for one written for any
row, such as `State.run`, and used at the empty one: SW-7542), or at a
row whose other operations never resume (`{Fail}`: SW-7580, §3.1), and
every clause is Tail or Abort on fusion's and the classifier's reading. `runFrom` does. A handler with a
General clause doesn't qualify, and keeps today's path whole (§3).

The handle site is rewritten to

```text
match Direct_C(c, env, s0) {
  Done(v, s)   => return clause, applied to v and s
  Raised(o, s) => the dispatch's arm for o, with s      -- an Abort clause: uses neither k nor jump
  Exit(r)      => r
}
```

### 2.3 The fallback is today's runtime, and it is local

`Direct_C(c, env, s)` can always be computed by the runtime that exists:
it is today's fold of `c`, started at `s`, with two changes the pass
makes to the handler's lambdas at compile time: the return clause
answers `Done(v, s)`, and each Abort arm answers `Raised(o, s)`. Call
that the **residual fold**. It needs no new runtime code.

So the pass never has to decide whether translating is safe. It starts
from the residual fold at the handle site, which is correct by
construction, and rewrites it inward by the rules of §2.4, each of which
is an equation between two ways of computing `Direct_C`. Where no rule
applies, the residual fold stays, for that sub-computation only, and the
code around it stays direct. A computation that is a multi-shot handler
in the middle of a parser, a closure from a data structure the pass has
never seen, a computation stored in a variable and run twice: all are
simply residual folds.

### 2.4 The translation

`T(c, s)` stands for `Direct_C(c, env, s)` being rewritten by the shape
of `c`; `env` is passed along unchanged and left out below.

| Computation `c` | `T(c, s)` |
|---|---|
| `Done(v)` | `Done(v, s)` |
| `Call(L(op x), done-k)`, `op`'s clause Tail | the clause's arm with `jump v s′` replaced by `Done(v, s′)`: inlined when small, else a call of the arm lifted to a function `C.op(env, x, s)` |
| `Call(L(op x), done-k)`, `op`'s clause Abort | `Raised(op x, s)` |
| `%EffectBind(c₁, λx. c₂)` | `match T(c₁, s) { Done(x, s₁) => T(c₂, s₁); other => other }` |
| `Call(o, k)`, `k` not `done-k` | as `%EffectBind(Call(o, done-k), k)` |
| a call `f(as…)` of a known function | `f!C(as…, env, s)`, the twin of `f` (§2.5) |
| `let`, `match`, `if`, `switch` | the same, with `T` in the body or arms |
| a closure literal applied where it's made | its body, as for a call |
| `apply g(as…)`, `g` unknown | `%applyDirect[C](g, as…, env, s)` (§2.6) |
| a row-polymorphic library function called at this row (`List.find` with an effectful test) | its twin, in which `bindIn row`, `doneIn row` and the other row eliminators are read as at any non-empty row: `%EffectBind`, `Done` (§2.7) |
| a handler inside, transparent for `C` | a `match` on the result (§2.8) |
| a handler inside of another ability, which only catches (built, SW-7581: below §2.8) | a `match` on the result, in the view under the catch |
| a handler inside, anything else | residual fold of the inner fold's result (stage 3 widens this) |
| anything else (a variable, a field, a native's result) | residual fold |

For the probe this gives, after the second `optimize`:

```text
fn Probe.sumUp!Counter(v0, v1, s) =
  match v0: List {
    Nil => Done(v1, s)
    Cons(head: v2, tail: v3) =>
      let s1 = %Nat.add(s, v2)                       -- bump's clause, in place
      if %Nat.leq(1000001, s) then Raised(%quit(UnitValue), s1)
      else Probe.sumUp!Counter(v3, %Nat.add(v1, s), s1)   -- still a tail call
  }
```

That is the twins' shape: `Step`, the state threaded, `stop` an early
return. A bind in tail position stays a tail call, so effectful loops
run in constant stack as they do today.

### 2.5 Twins

`f!C` is made on demand, once per function per convention, with the body
`T(body of f, s)` and two more parameters (`env`, when the convention
has one, and `s`). The original `f` stays: other code may still build
the tree. Lambdas get twins the same way (`λ!C`, taking the captures,
the arguments, `env` and `s`), lifted to functions as `opt.rs` already
lifts a closure applied where it's made. Twins carry their function's
own name in profiles and resource notes (`Parse.many`, not
`Parse.many!C`), as SW-7244 does.

A twin is only ever called where the fold would have run the
computation, with the state at that point, so a computation that is
built and never run still runs nothing.

### 2.6 Effectful function values: a second entry

This is SW-7241 §4's first and hardest item. A parser passed to `many`,
kept in `oneOf`'s list, or handed to itself by `recursive` has type `()
→ {Parse Char} a`: the type names the ability, not the handler, and the
value can go anywhere.

**Decision: closures made in twin code carry a direct entry, checked at
the call.**

- Where twin code builds a closure whose body `T` can translate, it
  builds it from a lambda that has two entries: today's code (which
  builds the tree, for any caller) and `λ!C`. A global function used as
  a value has its twin as its direct entry in the same way.
- `%applyDirect[C](g, as…, env, s)`, a new IR instruction on the machine
  and in native code: if `g`'s code has a direct entry for `C`, call it
  with `as…`, `env` and `s`; otherwise apply `g` as today and run the
  residual fold on the result. A one-entry cache at the call site makes
  the check a comparison **[estimated: under 10 instructions]**.
- The state and environment come from the **call**, not from where the
  closure was made. That is what makes it right without any analysis: an
  operation performed by a closure's body is answered by whichever
  handler encloses the place the closure is *run*. A closure made under
  one `Parse.run` and run under another gets the second one's state; a
  closure that leaves the handler and is run somewhere else is run
  through its ordinary entry.

This is what the twins measured: their parsers stayed function values
of type `State → Step a`, called indirectly, and the 3.59 and 3.91 were
measured that way.

**An entry must never be partial** (learned in stage 1, SW-7250). A
direct entry whose twin still holds a residual fold is far slower than
no entry: the fold starts a new handler on every call, where the
closure applied on the effect runtime stayed inside the one handler
already running. Listing every lambda made Day 18 4.2 times slower
(646 G against 152 G). So only *wholly direct* twins are listed: no
residual fold of their own, and every twin they call wholly direct,
the greatest such set (an iteration from "all without a fold"). A
lookup's own fallback doesn't count, as it runs only for a function
value with no entry. Two things then decide whether the hot path is
reached at all: the depth limit (a long straight line of operations
must call its continuation's twin rather than inline it, or it ends
in a fold), and §2.7 (`find`'s twin is partial unless its row
constants are put in first).

As built (stage 1), the entry is a leaf primitive, `%directEntry(g,
index, table)`, rather than an instruction: it reads the closure's
lambda, looks its twin up in a per-handler, per-arity constant table,
and gives `Entry(twin applied to the captures)` or `NoEntry`; the
twin is then called with the arguments and the state. A function used
as a value (`findAll instruction`) has an entry too, its own twin, from
a second part of the table's index by function number. The machine
and native code share the closure layout, so the one primitive serves
both, with no call-site cache.

The alternatives, and why not:

- **An escape analysis** (translate a closure to the handler's
  convention only if it provably stays under the handler): it must be
  right to be sound, it fails on closures in lists and records (which is
  where `oneOf` keeps them), and it gives up exactly on the code we
  didn't write. Rejected as the mechanism; nothing in this design
  depends on one.
- **Copies per call site** (December's specialiser makes the callee
  known, so no closure remains): the best code when it works, and it
  costs nothing at run time, but it reaches only closures passed
  straight to a function that merely applies them, three deep. It can't
  be the mechanism that correctness or the first stage's coverage rests
  on. It is stage 5, on top, measured by its own twin.
- **Evidence passing everywhere** (Koka: every effectful function takes
  the handlers in scope as a vector, and an operation looks its handler
  up and calls it in place if tail-resumptive; Xie et al. 2020, Xie and
  Leijen 2021, as read for `tail-resumptive-handlers.md` §2): a new
  calling convention for all effectful code and a replacement for the
  effect runtime. The second entry is the part of it that pays here: the
  "evidence" is `env` and `s`, passed only inside twins, for one handler
  known at compile time.
- **Capability passing** (Effekt: a handler is passed lexically as an
  argument, operations call it, and the optimiser then specialises it
  away; Schuster, Brachthäuser and Ostermann 2020, as summarised in
  `effect-runtime.md` §3 and `compiled-handler-dispatch.md`, prior art):
  it relies on handlers being lexical, so a capability can't escape. Our
  handlers are dynamic, and a computation is a value the kernel reasons
  about; `compiled-handler-dispatch.md` records the same conclusion.
- **What this pass is, in the literature's terms:** Eff's optimiser,
  which rewrites `handle c with h` by the shape of `c`, pushes handlers
  through `let`, `match` and `bind`, and specialises recursive functions
  to the handler around them (Karachalias, Koprivec, Pretnar and
  Schrijvers, OOPSLA 2021; read from Eff's source for
  `compiled-handler-dispatch.md`, prior art (c), which called it "the
  biggest win in the literature" and "a compiler project of its own").
  Lean gets the same effect by specialising monadic code to its monad
  (`native-strategy-survey.md` §0).

### 2.7 Effect-polymorphic library functions

`pick` runs `literal` inside `NonEmptyList.find`'s test, and `find` is
written for any row `{e}`. Its generic body tests the row at run time
(`bindIn row c k`). Called at the convention's row, the row is a
constant that isn't `Empty`, so the twin `find!C` reads `bindIn row` as
`%EffectBind` and `doneIn row` as `Done` (the mirror image of the
empty-row variants `specialise.rs` makes, whose inliner the pass
reuses), and translates the result by §2.4. The test itself is a
function value: `%applyDirect`. No copy per test is needed.

As built (stage 1, SW-7250): a call passing constructors without
fields for some parameters (`find(Ops, Total, …)`) gets a twin for
those constants (`find[Ops][Total][handled]`); a `match` on a slot
known to hold one takes its arm at compile time; and the test's
`apply` (`let r = apply test(x)`, read once on the arm left) is read
where it's used, as the IR is pure.

### 2.8 Nested forwarding handlers

`optionalFrom` and `attemptFrom` sit inside `runFrom`, pass every
operation on, and catch `stop` (with a `reset`). An inner handler is
**transparent for `C`** if each of its clauses is either Forward of the
same operation with the same argument, or Abort for an operation that is
also Abort in `C`. Then code under it performs operations exactly as
code under `C` alone, so it uses the same twins, and the inner handle
site is a `match` on what comes back:

```text
T(handle c with inner, s) =
  match T(c, s) {
    Done(v, s₁)   => T(inner's return clause applied to v, s₁)
    Raised(o, s₁) => T(catch(o), s₁)    -- inner's Abort clause for o if it has one, else Call(o, done-k)
    Exit(r)       => Exit(r)
  }
```

For `optionalFrom` that is the twins' three lines: `Done(v, s)` becomes
`Done(Some(v), s)`; a raised `stop` runs the clause `Parse.reset start;
None` from the state where it stopped, giving `Done(None, {s | at =
start})`; a raised `fatal` runs `Empty.absurd (Parse.fatal message)`,
which raises it again. `attemptFrom`'s return clause performs `mark`,
which is why the return clause goes through `T` too.

Because a transparent handler doesn't change the convention, parsers
nest to any depth with one set of twins. This works across function
boundaries with no extra machinery: the inner handle is in
`optionalFrom`'s own body, and the pass meets it when it makes
`optionalFrom!C`.

Not transparent: `labelFrom` (its `note` clause is Tail and changes what
`note` means below it) and `labelWholeFrom` (it has a state of its
own). Stage 1 leaves them as residual folds. Stage 3 handles them as
**layers**: a convention with a second handler on top, whose twins take
that handler's environment and state as well. Layers are capped (two)
so a recursive parser that labels itself can't make conventions without
end; past the cap, the residual fold.

**Built (SW-7581): a catch of another ability.** `Fail.toResult` inside
`State` code is not transparent in the sense above (its ability isn't the
convention's), but the same reasoning holds one level up. Its clauses
never resume, and it passes every other operation on, so the code under
it meets `C`'s handler exactly as code around it does, and an operation
of the catch's own ends that code there. The code under it is direct code
whose `Raised` may also carry one of the catch's operations, and the
handle site is the `match` above, with `catch(o)` the inner clause when
`o` is the catch's and the same `Raised` passed outwards otherwise. The
state in the `Raised` is the state at the failure, and the clause goes on
from it: the state's handler is outside the catch.

What is new beside §2.8's rule:

- *The code under a catch is of a larger row* (the catch's ability before
  the handler's), so it has a view of its own, like code under a row
  mapping: an operation there is `L` of the catch's or `R` of one of the
  row around, and a `Raised` names it so. Each catch takes its `L`s and
  takes the `R` off the rest, so catches nest (three deep; past that, the
  residual fold) and what reaches `C`'s handle site is named as `C`'s row
  has it. Twins are per function and view, as before.
- *Never resuming is read from the clause*, not the operation's type: no
  clause of the catch mentions its continuation. A handler that resumes
  an operation, once or more, is left to the runtime.
- *Passing the others on* is recognised as the forward the elaborator
  generates (`bind(Call(o, done-k), k)`), or, for a handler written for
  one row, read from the fold's table of skipped clauses, which already
  records how that forward renames operations for the row around.
- *The residual fold under catches* runs `C`'s handler with one more
  rule: an operation of a catch's is `Raised`. Its dispatch is made per
  view.

So a loop that catches on every step is one twin with a `match` a step,
where before it started a fold a step and was left to the runtime whole.

### 2.9 State threading and early return

SW-7241 §4's items 3 and 4 need nothing beyond what is above: the state
pattern is fusion's, already recognised and already rewritten to jumps;
an Abort clause is `Raised`, passed up by every `match` on a result.

The twins allocate a `Step` cell per call and a pair per operation, and
so will stage 1. Two things remove most of them later, neither needed
for the prediction: the second `optimize` inlines small clauses and
twins so that a `Done` built and matched at once is never allocated
(known-constructor, which `opt.rs` has), and stage 6 would return the
value, state and tag without a cell.

## 3. Which handlers qualify

| Clause or handler shape | What happens | Example |
|---|---|---|
| Resumes last, once (Tail), with or without a state | a direct call or inlined | `Parse.span`, `next`, `literal`, `mark`, `reset`, `note` in `runFrom` |
| Never resumes (Abort) | `Raised`: an early return | `Parse.stop`, `fatal`; `Fail.fail` (stage 4) |
| Resumes on some paths, not on others | `Done` on the first, `Exit` on the second | none in std today |
| State-passing handler, `state => …` with `k v s′` | the state is an argument | `Parse.runFrom` |
| Inner handler that only forwards and catches | a `match` at the handle site, same twins | `optionalFrom`, `attemptFrom`, `sectionLineFrom` |
| Inner handler that changes an operation, or has its own state | stage 3 (a layer); until then a residual fold | `labelFrom`, `labelWholeFrom` |
| Resumes once but does more afterwards (`let r := k v; f r`) | not a convention: today's path | none in the benchmarks |
| Resumes twice or more | not a convention: today's path | `Each.collect`'s `fork` |
| Keeps `k` for later (in a value, under a lambda) | not a convention: today's path | open-row state handlers: `IO.simulateWith`, `Terminal.toIO`, `scriptedHost` |
| Handler with a state, beside abilities whose operations never resume | their operations are one more Abort clause (§3.1) | `State.run` in `{Fail}` code: union-find |
| Handler beside an ability whose operations may be resumed | not a convention yet (§3.1) | `Fail.toResult` over `{Fail, IO}` code |

"Today's path" inside a twin means a residual fold; a handler that
doesn't qualify as a convention at all is simply left as it is.

Resume-once-then-more, and resume-twice, *could* be compiled by giving
twins a continuation argument instead of a return (the Eff rule in its
general form). That builds a closure per pending call, which is the
cost handler removal exists to remove, and today's runtime is already
linear and stack-safe for them. Left out on purpose; reopen only with a
program that needs it and its twin.

### 3.1 Open rows

A handler whose computation also performs operations it doesn't handle
(a parser that prints) must still hand those outward as data, from the
middle of direct code. Koka does this by "yielding": each pending call
returns a marker and adds itself to a continuation, which costs time in
proportion to the depth for every such operation
(`effect-runtime.md` §3). That is the quadratic behaviour the present
runtime was built to remove. So such handlers are out of scope here
([open-row-handlers.md](open-row-handlers.md) has the later stages);
`Partial` as the only other ability is the exception, and is §6.

**Built (SW-7580): a row whose operations never resume.** An operation
whose answer has a type without values (`Fail.stop: Text → {Fail} Empty`,
or a user's own) ends the run, so there is nothing to yield: a computation
at such a *failure row* is its result or its first operation. A state
handler there that is given its state at once is lowered to the closed
row's form, whose result is a computation:

```text
bind (foldComp done call c) (go => go s)
  = apply %EffectRunPure(%EffectFoldStateComp(done', call', c))(s)
```

with `call'` performing another ability's operation again, outside
(`Call(o, done-k)`), as one more clause that uses neither `k` nor the
jump. So the conventions, twins, entries and residual folds above serve it
unchanged. Two things are new:

- Which rows are failure rows is read from the operations' answer types
  (`crates/rt/src/final_rows.rs`), when the program is lowered. A function
  written for any row gets a copy for failure rows (`State.run[final]`),
  as for the empty one, only where that brings a state handler into view.
- A computation moved into a larger row (`%EffectTranslate(m, c)`: a
  `{Fail}` function called in `{State, Fail}` code) is translated in
  place. Its signature map is read as a renaming of operations
  (`crates/rt/src/direct/maps.rs`), and a twin is made per function,
  convention and renaming.

Left to the runtime: a handler not given its state at once, or given one
that might itself stop the run; a clause that resumes on some paths and
fails on others; a clause that captures; a catch inside the state's
computation (`State.run s (() => … Fail.toResult …)`), whose row holds
operations that resume.

## 4. Code size

- **What is copied.** One twin per function or lambda per convention it
  is reached under. A convention is a handler's code, so the count is
  per handler, not per call site and not per closure: every `Parse.run`
  in a program shares one set of twins of `Std.Parse`. Transparent inner
  handlers add none. A layered convention (stage 3) is a second set, for
  the code under that layer only.
- **Bound.** Twins may add at most the program's own size, or 32,768
  units of `opt.rs`'s `size`, whichever is more: the same rule and the
  same counter as December's `COPY_BUDGET`, kept as a separate
  allowance. When it runs out, the next call is a residual fold
  (correct, slower), and the run's profile says so. Layers are capped at
  two.
- **Expected** **[estimated]**: for the two parsers, the twins are the
  30 or so `Std.Parse` functions SW-7241 §1 lists plus the program's own
  parser, each about its original's size, so the code reachable from
  `main` grows by less than a quarter. Stage 5's per-closure copies are
  December's mechanism and spend December's budget.
- **A twin's own size is bounded too** (learned in stage 1's spike,
  [SW-7250](../reviews/SW-7250-native-spike.md)). Native code compiles
  a body of over 128 registers or 512 bytecode instructions on a slow
  path (its registers in a heap array made and released on every call),
  and no ordinary body is near either. Twins that inlined every clause
  and continuation were ten times over both, and Day 18 ran at 256 G
  against main's 153 G; with continuations called past 8 binds deep and
  slots shared by scope it runs at 56 G. So a twin stays under the
  backend's limits by construction: past a size budget, a continuation
  or a lambda applied is a call of its own twin. As built (lane 3) the
  budget is 300 IR nodes, counted as the twin grows (about 1.5 bytecode
  instructions each); every body of Day 18 and Day 3 of 2024 is then
  under 512 instructions and 128 registers. Day 18's bytecode is 3.9
  times its size with entries off and Day 3's 5.6 times, not the quarter
  more estimated above.
- **How it's measured**, in stage 2's report: the number of twins and
  the IR's `size` before and after for each of the core ten and for the
  largest AoC day; the native code bytes of `build --native`; and
  start-up instructions on a three-line input (compile time for `run`),
  as SW-7241 took them. A program with no handler in view must show no
  change in any of the four.

## 5. Agreement and soundness

**The specification** is what it is today: the reference evaluator on
the kernel's term. The kernel never sees a twin; no hash, proof or
`docs/core.md` rule changes. A backend can only get a program's output
wrong, never make a false proof check (`native-strategy-survey.md`
§1.6).

**Why the output can't change.** Every rewrite of §2.4 and §2.8 replaces
one way of computing `Direct_C(c, env, s)` by another; the starting
point, the residual fold, is today's runtime. The facts each rule rests
on: a Tail clause's `k` is used once, last (the classifier's
definition, shared with fusion, so the two can't disagree); an Abort
clause's result doesn't depend on `k`; handlers are deep, so the rest of
the computation runs under the same handler; and generated code is pure
and total, so nothing observes when a twin runs. The second entry adds
one more: a twin's meaning doesn't depend on where its closure was made
(§2.6).

**The machine and native code** run the same IR, so they agree with
each other by construction, down to the allocation trace that
`effect_examples_agree_with_the_machine` compares. JavaScript keeps its
own lowering and today's runtime (as for compiled dispatch and fusion's
jump); its output is still compared.

**What changes, and is allowed to:**

- **Step counts fall**: fewer frames are entered. A step limit is
  reached later, never sooner. D3447 makes changes that only lower
  step, frame or allocation counts the orchestrator's call.
- **Allocation counts and traces** change, on both runners alike.
- **`--profile` and resource notes** name the twins by their function's
  name; the effect runtime's own counters (binds, routes) fall to zero
  for direct code, and snapshots that pin them are re-recorded.
- **The depth limit** (Q1). Today a handled recursion that isn't a tail
  call keeps its pending calls on the heap: 20 million deep finishes
  (1.3 GB, 89 G instructions). The same recursion without effects stops
  at 16 million frames natively **[both measured, §11]** and 2 million
  on the machine. A twin is an ordinary function, so it gets the
  ordinary limit.

**Tests that pin today's behaviour and must pass unchanged**: in
`crates/rt/tests/it/`: `effect_runtime.rs`, `differential.rs` (every
runner against the reference evaluator), `dispatch.rs`,
`clause_kinds.rs`, `partial_handlers.rs`, `tick_counts.rs`,
`alloc_trace.rs`; in `crates/native/tests/it/`: `n4.rs`
(`handlers_agree_with_the_machine`,
`effect_examples_agree_with_the_machine`) and `specialised.rs`; the
CLI's `running` `effect_runtime` and `aoc_answers`; and `Std.Parse`'s
own tests in std.

**New tests**, each run on the reference evaluator, the machine and
native code, and with the pass switched off (`STITCHWORT_DIRECT=0`, a
permanent switch, for exactly this comparison and for bisecting):

- one program per rule of §2.4 and §2.8, including an operation whose
  clause branches between resuming and not;
- a closure made under one `Parse.run` and run under a second, nested
  one, with different inputs;
- a closure made under a handler, returned out of it, and run under a
  different handler of the same ability;
- a computation bound to a variable and run twice, and one built and
  never run;
- a multi-shot handler (`Each.collect`) inside a parser, and a parser
  inside a multi-shot handler;
- `stop` raised through three nested `optional`s, and `fatal` through
  the same;
- a handled tail loop of ten million rounds in constant stack, and a
  handled non-tail recursion a million deep within the default limits;
- the twin budget exhausted (set low by an environment variable): the
  same output;
- the two benchmark programs against their SW-7241 twins: the same
  answers.

Overmind's rolling check covers the whole-AoC answers. In compute mode,
the differential fuzzers run with the switch on and off.

**Review.** The silent, costly mistake here is a miscompiled effectful
program. Stage 1's diff gets an Opus review of each rule against its
equation, with the rules table of §2.4 as the checklist.

## 6. With `Partial` as recursion, and with compiled dispatch

**SW-7244 (`{Partial}` recursion as ordinary recursion).** The same
idea for a different carrier: its `T` maps `Delay` expressions to plain
code with a `%tick` before each recursive call; this one maps `Comp`
expressions to plain code that threads a state. They share `direct.rs`,
the twin naming, and the "anything else runs on the old runner from
here" fallback (its `%runPure`, this note's residual fold).

- Order: SW-7244's stage 1 first if it is ready (it is the smaller, and
  has no closure problem); this design's stage 1 doesn't depend on it.
- SW-7244's stage 3, partial code with other abilities (`{Fail,
  Partial}`), becomes a convention whose twins also tick: a handler at
  the row `{Partial}` qualifies as one at the closed row does, with
  `%tick` where the recursion request was. Those twins are not total,
  so they follow SW-7244's rule (not sent back through `optimize`; every
  tick bound by a `let`). It is this note's stage 4.
- Neither parser benchmark uses `Partial`, so stages 1 to 3 here don't
  meet it.
- Built (SW-7582), as stage 3 of
  [open-row-handlers.md](open-row-handlers.md) §2.3, which says what it
  covers. The convention isn't "as at the closed row": a handler around
  partial code is a `Delay` with its own shape, read by
  `direct/handlers/partial.rs`, and it has no residual fold, so a site is
  rewritten only when all the code under it is direct.

**Compiled handler dispatch and fusion** stay, and are the pass's input:
the dispatch closure is where the clauses are read from, and fusion's
jumps are how a Tail clause is recognised. They remain the run-time path
for every handler that doesn't qualify and for every residual fold.
`compiled-handler-dispatch.md` foresaw this use ("the dispatch is the
natural input for it").

**Operations in place** (shelved, D4076) is unaffected and stays
shelved: it made the run-time path cheaper; this removes the path.

## 7. Stages

Each stage states its prediction first and stops under half the
predicted saving (the rethink's §4). Instructions retired by `run
--native`, start-up taken off, inputs and method as SW-7241. "Today"
figures are SW-7241's **[measured]**; predictions are **[estimated]**
from the twins, with a fifth added for what the twins don't have (the
entry check, anything unforeseen). Times are agent time.

**Stage 0: the ceiling. Done** (SW-7241): expressions 78.2 G to 21.8 G,
scan 50.8 G to 13.0 G.

**Stage 1: one closed state handler, on expressions** (Opus, two lanes
one after the other; about 3 hours each). The thinnest piece that can
move a real benchmark, because expressions needs all of it:
`direct.rs` with §2.4's rules; twins of functions and lambdas; the
handle-site rewrite for a fused state handler with Tail and Abort
clauses; transparent inner handlers (`optionalFrom` is under every
`many` and `oneOf`); row-polymorphic twins (`find`, for `pick`); the
residual fold; `STITCHWORT_DIRECT=0`; the first lane ends with the
machine running it and §5's tests passing with `%applyDirect` always
taking its fallback. The second lane adds the second entry and
`%applyDirect` on the machine and natively, and measures.

- *Prediction*: expressions 78.2 G to **26 G or less** (3.0 times).
- *Stop*: above **52 G** (under half the predicted saving of 52 G).
  Write up where the instructions went, using the count of operations answered
  directly against those answered by a residual fold, and don't polish.
- Also reported, not gated: scan (expected to move with it, since
  `attemptFrom` falls under the same rule), and the first lane's result
  alone, which is expected to be near zero or a loss: without the
  second entry almost every parser is behind an unknown call. That is
  not a stop.
- *As built* (SW-7250, three lanes and a spike; measured at ×180 for
  expressions and ×200 for scan, where main is 153.1 G and 170.1 G):
  expressions **55.8 G** (2.74 times; the prediction, scaled, was 52 G,
  so just short; the stop, 103 G, is far off), scan **53.2 G** (3.20
  times, stage 2's predicted ratio already). Entries are on by default
  (`STITCHWORT_DIRECT_ENTRY=0` switches them off;
  `STITCHWORT_DIRECT_HANDLERS=0` switches off handler removal alone,
  keeping SW-7245's `{Partial}` twins, and `STITCHWORT_DIRECT=0` both).
  Two things the plan
  didn't have: a size budget per twin (§4), and entries for functions
  used as values, not only closures (`findAll instruction` passes a
  function; without its entry, scan's hot path stayed a residual fold).
  Details in the performance log.

**Stage 2: the rest of the parsers, and the accounting** (Sonnet, about
2 hours). Whatever scan, bridge and disk reach that stage 1 didn't
(`sectionLineFrom`, other `Std.Parse` functions); the twin budget and
its profile line; §4's size and start-up table; twin names in profiles;
the performance-log entries.

- *Prediction*: scan 50.8 G to **15.6 G or less**; if SW-7248 is in
  `main` by then, 6.46 G to **2.9 G or less** (the twin with
  `findAllStarting` is 2.40 G).
- *Stop*: scan above **33.2 G** (or above 4.7 G after SW-7248).
- bridge (80% parsing) and disk (44%) **[shares measured, SW-6653]**:
  about 2.4 and 1.5 times if their parsing gains what expressions' does
  **[estimated from a share, so low confidence; the rethink's rule says
  expect less]**. Reported, not gated.
- Then the timed comparison on Overmind (`task bench:compare`), which is
  the decision measure.
- *As built* (SW-7369; details in the performance log). Measured first:
  on the real inputs scan, bridge, disk and expressions route **no
  operation** through the effect runtime (`run --machine --profile`:
  "still on the effect runtime: 0 operations routed"), and their residual
  folds (4 to 12 per program, `STITCHWORT_DIRECT_RESIDUALS` lists them)
  are all in cold code. So there was no coverage to add: scan is 53.2 G at
  x200, against the prediction scaled to that scale (15.6 G x 170.1 / 50.8)
  of 52.2 G, and what is left over the hand-written twin is the
  mechanical-against-hand-written gap of stage 5. `sectionLineFrom` changes
  `stop` (a layer, stage 3) and none of the four programs parses a section.
  bridge and disk are 25.6 G and 33.3 G, unchanged: they aren't parse-bound
  now. Built: the twins' allowance (§4: the program's own size or 32,768
  nodes, counted as the originals' size; past it a residual fold), the
  profile line (`handler removal: N twins (S nodes, allowance A), F residual
  folds in twins`, the twins refused, and the effect runtime's operations
  and binds; the machine's profile only), and twin names in profiles
  (`Std.List.find[handled]`). Size and start-up are in the log's table:
  native executables grow 14 to 38% on the four, start-up by 0.5 to 0.7 G
  of 2.3 to 3.0 G.

**Stage 3: handlers that change an operation or keep their own state,
as layers** (`labelFrom`, `labelWholeFrom`; Opus). *Twin first*: matcher
is the only benchmark that reaches one, and what share of it is parsing
under `labelWhole` isn't known. Write matcher's parser by hand as stage
3 would compile it; build only if the twin is 1.5 times or better on
matcher, with the prediction and stop taken from it.

**Stage 4: handlers that only catch, and `Partial` underneath** (`Fail`'s
handlers; SW-7244's stage 3; Opus). `Fail.toResult` and its relatives
are all-Abort handlers, and nearly every AoC `main` runs under one, but
they reach the runtime through a different form (`foldCompD` on a
divergence index, operations-in-place.md §10) and no benchmark is known
to perform `Fail` operations in a hot loop. *Twin first*: one
`{Fail}` loop and one `{Fail, Partial}` loop by hand.

**Stage 5: December's specialiser on twins** (Opus). Copies of twins for
known closures (`many` for its step), literal lists of alternatives
unrolled, results built and matched at once not allocated. This is the
compiler doing what SW-7241 §1 says the twins deliberately didn't. *Twin
first*: the mechanical twins with their combinators specialised by
hand. The room it works in is the gap between the mechanical and
hand-written versions: 3.2 times on expressions, 2.2 on scan, of which
SW-7241 §2 attributes most to the library's own data (states, marks,
lists, notes), which this stage doesn't touch.

- *Twin first* (SW-7371, [../reviews/SW-7371-stage5-twin.md](../reviews/SW-7371-stage5-twin.md)):
  the hand-specialised twins are 1.50 and 1.46 times today's compiled
  code; the mechanical twins, which the optimiser already runs over as
  ordinary code, 1.32 and 1.25. So stage 5 is two steps: step 1 runs the
  optimiser over the twins (expressions 56.84 G to **45.9 G or less**,
  stop above 51.4 G; scan 53.19 G to **44.7 G or less**, stop above
  48.9 G); step 2 unrolls literal lists of alternatives.
- *Step 1, the design point* (SW-7374). The optimiser assumes every body
  is pure and total: it drops a `let` nothing reads and copies work into
  branches. SW-7245's `{Partial}` twins aren't total (every `%tick()` and
  every call of a twin must stay, bound by a `let`), which is why
  `direct` runs after `optimize`. Of the two options SW-7371 named, the
  second, sharpened: **the second run sees only handler twins, and runs
  before the `{Partial}` twins exist.** `direct::apply` makes the handler
  twins, then optimises them, then makes SW-7245's twins. Handler twins
  are twins of code under a handler at the closed row (§2.2: the fold is
  under `%EffectRunPure`), so no `Partial` is in them and they are as
  pure and total as the code the first run saw; at that point no
  `%tick()` exists anywhere in the program, so no rule can drop one, and
  the `{Partial}` twins are made from the result exactly as today and
  never optimised. Restricting the run to let-keeping rewrites instead
  would have meant auditing every rule of `opt.rs` for one that drops or
  moves a `let`, and keeping it so, to protect code (`{Partial}` twins)
  that this ordering never shows the optimiser at all. When stage 4 makes
  handler twins at the row `{Partial}`, those twins tick, and are left
  out of the second run as SW-7245's are.

  What the second run does differently from the first: it simplifies
  only the twins (and the copies it makes of them), reading every other
  body as the first run left it; it makes no closure of a new lambda from
  a known closure (`closure`'s constant captures, `Redirect`'s copies),
  because a direct entry finds a closure's twin by its lambda, and a
  closure of a new lambda would find none and take the residual fold
  (other rules still make lambdas, bind reassociation among them; a
  closure of one answers `NoEntry`, which is always correct, only
  slower); and it knows
  `%directEntry` of a known closure or function, with the constant
  table, as the `Entry` of its twin or `NoEntry`, so a twin copied for a
  known closure calls that closure's twin directly (`many[handled]` for
  `chainLeft`'s step). Its copies spend what is left of the twins'
  allowance (§4), not December's `COPY_BUDGET`. `STITCHWORT_DIRECT_OPT=0`
  switches the second run off; `STITCHWORT_DIRECT=0` and
  `STITCHWORT_DIRECT_HANDLERS=0` leave it nothing to do.
- *Step 1 as built* (SW-7374; details in the performance log):
  expressions 56.80 G to **50.40 G** (inside the stop line, short of the
  prediction), scan 53.31 G to **50.62 G** (above the stop line), bridge
  25.62 G to 24.61 G, disk unchanged. Expressions gains where `many` and
  `chainLeft`'s step are copied for their closures and call the closures'
  twins directly. Scan's parsers are in lists of alternatives, from which
  no closure is known, so the copying has nothing to work on there: that
  is step 2's ground, and the mechanical twin's lead over the compiled
  code on scan was mostly not this optimiser's to take. Each twin call's
  `Direct.Step` cell, built and matched again by its caller, is also left.
- *Step 2 as built* (SW-7375; details in the performance log): a
  specialiser rule on known constructor chains, not on `Parse`. A literal
  list (a chain of a type's constructors, at most `UNROLL_CELLS` = 8, at
  least one element) given to a recursive function that takes that
  argument apart is a shape of its own (`Simp::spine`): the function is
  copied for it, its match takes one arm, and the call on the rest gets a
  copy of its own, down to the list's end, so each element is known where
  it's used. The elements' functions are copied for even though they
  change from round to round (Lean's rule asks that they don't); the
  chain bounds the copies, with `COPIES_PER_FUNCTION`, the early-copy
  depth and the budget as before, and the cost and `Own` checks still
  leave unused a copy that would build the list again. It works in both
  runs: in plain code where the recursion is a direct call
  (`List.find` with a pure predicate, a user's `firstSome`), and in the
  handler twins, where `oneOfFrom[handled]` and `List.find[handled]`
  (`pick`) unroll and each alternative's twin is called directly. Plain
  code over `{Parse}` keeps its recursion in a bind's continuation, which
  no copy reaches; its twins carry it. Two supporting changes: a `let` of
  a small literal is split into `let`s of its parts, as records of
  functions already were, so a match on it takes its arm; and the second
  run reads a twin's parameters through the names the unsimplified twin
  binds them to (`unaliased`), without which no rule saw a twin's list or
  closure parameter used. A list built at run time (Day 18's
  `operators.map`) isn't unrolled. `STITCHWORT_UNROLL=0` switches it all
  off. Measured (whole stage 5, against step 1): expressions 50.61 G to
  **48.50 G** (prediction 41.7 G, stop 49.3 G), scan 50.65 G to
  **43.19 G** (prediction 39.7 G, stop 46.4 G): both inside their stop
  lines, both short of the prediction. Expressions' remaining gap to the
  hand-specialised twin is mostly not literal lists **[estimated, not
  profiled]**: `pick` over a list built per try, and the small
  combinators' `Step` and `Option` results built and matched at once
  (SW-7371's third kind), which neither step removes.
- *The rewrapped results, measured* (SW-7377; performance log): case of
  case reaching a combinator's rewrapped `Direct.Step` (`Done(Some(x),
  s)` matched at once by its caller), prototyped behind a switch, takes
  expressions 48.51 G to 48.17 G (-0.7%) and scan 43.22 G to 42.19 G
  (-2.4%), at +3 to 5% executable size: under the 5% bar, not built.
  The twins' results are about 11 M and 6 M cells a run against 4,500
  to 7,000 instructions of other work each, so stage 6's cell alone is
  worth about 1 to 2% **[estimated]** on these two.

**Stage 6 (candidate): results without a cell.** A twin returning its
value, state and tag in registers. It can't be written in Stitchwort,
so its ceiling is a spike on a branch, per the rethink's §4.4. No
number until then.

Not planned: handlers beside operations that may be resumed (§3.1; designed in
[open-row-handlers.md](open-row-handlers.md)), continuation-passing twins for
General clauses (§3), JavaScript.

## 8. What it does to the abstraction tax

The rethink's Q3 (D4110) proposes reporting the *abstraction tax*
(idiomatic code against its plain twin) apart from the backend gap. In
instructions **[measured, SW-7241; the last column from its §3]**:

| | today | after handler removal (the twin) | with SW-7248's `findAll` as well |
|---|---:|---:|---:|
| expressions, against hand-written | 11.4 | 3.2 | 3.2 (first-character dispatch: 2.9) |
| scan, against hand-written | 8.66 | 2.21 | 0.41 (2.40 G against 5.86 G) |

- Handler removal takes the tax on these two from about 10 to about 2
  to 3. It does not by itself reach "within 2 times of the plain twin"
  on expressions: what is left is `Std.Parse`'s data (a state and a mark
  rebuilt per step, notes, lists of alternatives), which is library
  work (the rethink's §5.2), and stages 5 and 6.
- **Order with SW-7248** (`findAll` skipping to a possible start, −87%
  on scan alone): independent of this work and far cheaper, so do it
  now. The two stack: scan 50.8 G to 6.46 G with it, to 13.0 G with
  handler removal alone, to 2.40 G with both. It does shrink handler
  removal's own ratio on scan from 3.91 to 2.69, which is why stage 2
  states both stop numbers.
- **What moves in the core ten** **[estimated]**: the two parsers alone
  are worth about 23% on the geomean of instructions (3.59 and 3.91
  times on two of ten); with bridge and disk at their share-based
  guesses, about 32%. The other six have no handler in their hot path
  and don't move.

## 9. Risks

- **Coverage on code we didn't write.** The benchmarks are covered by
  construction (the twins are them). A program that builds its parsers
  outside the handler (in `main`, in a record) calls closures with no
  direct entry: correct, and no faster than today for those calls.
  Stage 2's profile line (operations answered directly against through
  a residual fold) makes this visible; Q2 asks how loudly.
- **A residual fold in a hot loop costs a handler start each time**
  (closures and a fold: compiled dispatch took 1.5 to 1.9 K instructions
  off each, `compiled-handler-dispatch.md` §0, and some remain), so partial coverage can be slower
  than none. If stage 1's counts show this, the fix is to leave a whole
  call tree on today's path when its entry is residual, not to polish.
- **The second entry is new run-time surface** on the machine and
  natively (one instruction, one table). It is the only run-time change
  in stages 1 to 5.
- **Passes after `direct`** see more ordinary code than before; twins
  without `Partial` are pure and total, so nothing new is asked of them.
  Twins with ticks (stage 4) follow SW-7244's rules.
- **The depth limit** (Q1).
- **Bridge, disk and matcher are guesses** until their twins or stage 2
  measure them.

## 10. Questions for Matt

**Q1: May a handled recursion that isn't a tail call have the ordinary
depth limit?** [rec: yes]
Answered yes by Matt on 18 Dec 2026 (D4112).

- The problem: today such a recursion keeps its pending calls on the
  heap and has no depth limit short of memory: 20 million deep finishes
  **[measured]**. Compiled as plain code it would get the limit all
  plain code has: 16 million pending calls natively, 2 million on the
  machine and in the playground, then "recursed more deeply than
  allowed". Loops (tail calls) are unaffected. It is the same edge as
  `partial-as-recursion.md`'s Q1.
- The change: accept the ordinary limit for code whose handler was
  removed. The alternative is to keep deep non-tail effectful calls on
  the heap, which keeps the closure per call and most of the cost.
- What it should do: nothing for any program in the repo (none is known
  to recurse that deep under a handler); a parser over a 2-million-item
  input, recursing per item without a tail call, would stop in the
  playground where today it finishes.

**Q2: Should the compiler say when a handler was *not* removed?** [rec:
a line in `--profile` only, from stage 2; no warning or hint]

- The problem: after this, effectful code has two speeds, about 3.5
  times apart, and which one a program gets depends on things the
  source doesn't show (was the parser built under the handler, does the
  handler resume last). `W-ARRAY-COPY` is the precedent for telling the
  user about a silent slow path.
- The change: `--profile` reports, per handler, operations answered
  directly and operations that went through the run-time path, and why
  (a clause that resumes later, a closure with no direct entry, the
  budget). No diagnostic at `check`.
- What it should do: someone asking "why is my parser slow" gets the
  answer from the profile; nobody is warned about code that is correct
  and merely not at its fastest. A `check`-time hint can be added later
  if real programs fall off the fast path often.

**Q3: Is "closed handlers whose clauses resume last or never" the right
scope for now, leaving the roguelike's and the simulators' handlers on
today's path?** [rec: yes]

- The problem: `Terminal.toIO`, `IO.simulateWith` and `scriptedHost` are
  state handlers at an open row, and `Each.collect` resumes twice. None
  qualifies (§3, §3.1), so `games/rogue` and simulated runs gain nothing
  from stages 1 to 5.
- The change: none now. Doing them needs the yielding scheme of §3.1,
  whose cost grows with call depth, or a different design.
- What it should do: keep the work on the shape that is 59% of the core
  ten's time. Revisit when a profile of the roguelike or a user program
  shows such a handler in a hot path, with its twin written first.

Decided here, as implementation: the pass's place and form (§2.1), the
three-way result, the residual fold as the fallback, the second entry
over an escape analysis, transparency as the rule for nested handlers,
the budget rule, the permanent off switch, the stage order and models,
and SW-7248 going ahead independently.

## 11. Probes, sources and limits

**Probes** (`docs/reviews/SW-7247-probes/`; the main checkout's release
binary on the evening of 18 December, Speedwell, `nice -n 15`, one run each):

- `p.sw`: a two-operation state handler, `STITCHWORT_DUMP_IR`. §1's IR
  is its output, trimmed.
- `d.sw`: `1 + deep more` after one operation, under a state handler,
  against the same recursion with no effects, `run --native`:

  | | depth 1 million | depth 20 million |
  |---|---|---|
  | handled | finishes; 5.1 G instructions, 121 MB | finishes; 89.2 G, 1.28 GB |
  | plain | finishes; 0.8 G, 427 MB | `E-RESOURCE`, "recursed more deeply than allowed", 15,999,999 frames pending |

  So one handled non-tail call costs about 4,400 instructions today.

**Read in full**: `native-performance-rethink.md`,
`docs/reviews/SW-7241-mechanical-twins.md` and
`SW-7241-twins/expressions-mechanical.sw`, `partial-as-recursion.md`,
`compiled-handler-dispatch.md` §0 to §3 and its prior-art verdict, Eff
and (c) passages, `native-strategy-survey.md` §0 and §1,
`tail-resumptive-handlers.md` §2, `effect-runtime.md` §3 (handlers
compiled for speed), `operations-in-place.md` §10 (the census),
`docs/reviews/SW-2135-stage1a.md`; the module headers of
`rt/specialise.rs`, `opt.rs`, `fusion.rs`, `clauses.rs`, `effect.rs`,
`lower.rs` (`lower_roots`) and `ir.rs` (`Expr`); `Std.Parse`'s ability
and five handlers.

**Not read**: the rest of `effect-runtime*.md` (the runtime's own
stages, review and allocation notes), the scan twins line by line, and
the bodies of `opt.rs` and `dispatch.rs`.

**Limits.**

- Koka, Effekt and Eff are cited as this repository's earlier notes
  read them (papers and source, with commits, listed in
  `tail-resumptive-handlers.md` "Sources" and
  `compiled-handler-dispatch.md` "References"); I did not re-read the
  papers for this note.
- The entry check's cost, the twins' code size and the stage times are
  estimates. Bridge's and disk's gains are from parsing shares, not
  twins.
- I did not check that a lambda's body can always be recognised as a
  computation from its shape in the erased IR (§2.6 builds a direct
  entry only where `T` translates the body, so a miss costs speed, not
  correctness), nor how `opt.rs` numbers lambdas it copies with
  constants put in, which decides whether two inlined copies of one
  handler stay one convention. Both are for stage 1's first hour.
- The probes are single runs under load; their instruction counts are
  solid and their times are not quoted.
