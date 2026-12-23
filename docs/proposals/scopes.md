# Scopes: "close this afterwards, whatever happens" (SW-7675)

23 December 2026, Fable, a paper lane. It follows
[parking-experiment.md](parking-experiment.md) §3 and §7,
[concurrency.md](concurrency.md) §1.4 and §4, and
[host-abilities.md](host-abilities.md) §4.3. Nothing here is built. The
samples in [scopes/](scopes/) check and pass their tests with the compiler
of tonight's `main`; one of them carries a proved law.

Each fact is marked: **[run]** run for this paper (the sample is named),
**[read]** read in this repo, **[web]** looked up (source beside it; see §8
for how far to trust the quotes), **[guess]** an estimate or an argument not
run.

## 0. The page that stands alone

**The problem.** A program opens a file, a connection or a transaction and
means to close it. Today the only way to say so is to write the close
after the work:

```
let ledger := Files.open "ledger"
Files.write (ledger, "row")
let pence := price ()          -- may fail, may be dropped, may be run twice
Files.close ledger
```

If `price` fails through any handled ability, or a handler drops the rest
of the program at it (a time limit), the close never runs. If a handler
runs the rest twice, it runs twice. Nothing says so
(parking/scopes.sw **[run]**, there). A service that leaks one connection
per failed request runs out of them **[guess]**.

**The options, on that program.**

| | What you write | Who closes |
|---|---|---|
| A. A library function | `withFile "ledger" (ledger => …)`, built on `closing open close body` | the function, after the body, also when the body fails with `Fail` |
| B. The handler at the edge owns the files | the same, or no close at all | the function when it can; otherwise the handler that answers `Files`, when the program (later: the request) ends |
| B′. The same, with the program's own actions | `Later.defer (() => Log.say "request: end")` | `Later.run`, at its end |
| C. The runtime, at the last reference | just `Files.open "ledger"` | the runtime, when nothing holds the handle any more |
| D. A new handler clause | `handle … with \| finally => Files.close ledger` | every handler that drops a continuation runs the clauses inside it first |
| E. Types | A, plus the compiler refusing a `resume` used twice, or never, around it | the function; the cases it can't see no longer check |

**What each does, case by case.** A, B and B′ ran; C, D and E are argued.

| Case | A [run] | B [run] | C [guess] | D [web, guess] |
|---|---|---|---|---|
| Normal return | closed as the scope ends | the same | closed when the handle is last used | closed as the scope ends |
| The body fails with `Fail` | closed, then the failure carries on | the same | closed when the abandoned code is freed [read] | closed |
| The body fails some other way (`Throw e`, `Abort`, a time limit) | **never closed** | closed when the program ends | closed when the dropped code is freed | closed, unless the continuation was kept and then forgotten (a parked request): **never** |
| A handler outside runs the body twice | **closed twice** | closed once; the second run's writes are refused | closed once, after both | **closed twice** (Koka's book says so) |
| The close itself fails | its failure replaces the body's; outer scopes still close | at the end there is nobody to tell | nobody to tell | as A |
| Nested scopes | inner first | newest first | whatever order the values die in | inner first |

**The finding.** A function inside the program can only catch the ways of
leaving it knows by name. `closing` knows `Fail`; the target service
([layered.sw](microservices/layered.sw)) fails through its own `Throw e`,
which `closing` has never heard of **[read]**. Unison's `bracket` has the
same hole and its documentation says so **[web]**. The only place that
sees every way out is whoever answers the operations: the handler at the
edge of the program, which for a real service is the host. From there
"dropped" needs no new idea: the program simply performed an open and
never the close, and the owner can see that. That is also why it can be
proved: `balanced` in [scopes/owner.sw](scopes/owner.sw) says every
program that performs only `Files`, with **any handlers at all** inside
it, has as many files closed as opened, by itself or by the owner
**[run]**. The kernel checked it; it took 20 lines.

**Recommendation: A and B together, nothing new in the language.**

1. `closing` in the standard library (ten lines), and each resource
   offered as a `with…` function built on it. It closes promptly on the
   ordinary paths. Its documentation says what it can't see.
2. The host's table of handles, already planned (host-abilities.md §4.3),
   is the owner: it refuses a use or a second close of a closed handle
   (planned), and it closes what is left when the program ends, and when
   there are requests, what a request left when the request ends (this
   part is new, about a lane-hour on top of that plan **[guess]**).
   Closing at the last reference stays as planned: it makes the common
   drop prompt. The sweep is what the guarantee rests on.
3. A transaction is the same shape: left open means rolled back, and the
   commit is the last line of the scope. The scheduler in
   parking/scopes.sw already does this **[run]**, there.

Leave until there is need: the program's own code running after a drop
(B′), a `finally` clause in handlers (D), and types for one-shot
continuations or regions (E). §6 says what would make each needed.

**Questions for Matt** (§7): two, both with "the simple start" as the
recommendation.

## 1. What is already known, and what this adds

parking/scopes.sw and concurrency.md §1.4 show the bare scope (before,
body, after) skipped on a handled `Throw`, skipped on a drop, and run
twice on a double resume **[run]**, there. This paper doesn't repeat
those. Its samples are the options:

| File | What it is | Tests |
|---|---|---|
| [closing.sw](scopes/closing.sw) | option A: `closing`, over normal return, failure, a drop, a double resume from outside and from inside, nesting, a failing close, a failing open | 8 |
| [owner.sw](scopes/owner.sw) | option B: the same program under a handler that owns the files; the law `balanced`, proved | 7, 2 theorems |
| [later.sw](scopes/later.sw) | option B′: deferred actions, at the edge and further in | 4 |

Run one with `stitchwort test docs/proposals/scopes/owner.sw`; `stitchwort
audit` on owner.sw passes both theorems with no assumptions **[run]**.

## 2. How others do it

| System | The construct | Dropped continuation | Resumed twice |
|---|---|---|---|
| Koka | `finally` in a handler: "always executed when either returning normally, or when unwinding for a non-resuming operation" ([book](https://koka-lang.github.io/koka/doc/book.html#sec-resource)) **[web]** | An ordinary `ctl` clause that doesn't resume finalizes the continuation for you, running the `finally` clauses inside it. `raw ctl` doesn't: "it is now the programmers' resposibility to ensure the resumption is eventually resumed or finalized" (book, sic) **[web]**. In the 2018 design the handler had to call `finalize` itself, and "there is no guarantee that all finally clauses are executed" ([MSR-TR-2018-10](https://www.microsoft.com/en-us/research/wp-content/uploads/2018/04/resource-v1.pdf) §8.8) **[web]** | "the second time it resumes the file handle will be closed again which is probably not intended"; "There is active research into using the type system to statically prevent this" (book) **[web]**. `initially` re-runs set-up "every time a particular resumption is resumed more than once" **[web]** |
| OCaml 5 | `Fun.protect ~finally`, and `discontinue k exn` to end a continuation by raising in it ([manual](https://ocaml.org/manual/5.3/effects.html), [Fun](https://ocaml.org/manual/5.3/api/Fun.html)) **[web]** | "there is no check to ensure that the continuations are resumed 'at least once'"; not resuming leaks the fiber and what it held. A finaliser on the continuation is possible but "the runtime cost of finalisers is much more than the cost of capturing a continuation", so the advice is to resume or discontinue exactly once **[web]** | Refused at run time: `Continuation_already_resumed` **[web]** |
| Effekt | No `finally` in the documentation pages read; regions are for mutable state, and capture tracking keeps a capability from leaving its scope ([captures](https://effekt-lang.org/tour/captures), [regions](https://effekt-lang.org/tour/regions)) **[web]**. A 2025 paper adds dynamic wind to Effekt for this ([Voigt, Schuster, Brachthäuser](https://pl.cs.uni-tuebingen.de/publications/voigt2025dynamic/)); only its abstract was read **[web]** | not found | Continuations are multi-shot; a region's state is restored on each resume **[web]** |
| Unison | `Exception.bracket`, `Exception.finally` in base ([bracket](https://api.unison-lang.org/users/unison/projects/base/releases/9.0.0/definitions/by-name/abilities.Exception.bracket)) **[web]** | "It is possible that onComplete never runs, if op or make use an ability that can terminate the computation"; "It's best to convert those abilities to Exception before calling bracket" **[web]**. Option A exactly, hole included | nothing found |
| Haskell `bracket` | Release runs if the body raises, then the exception is raised again ([base](https://hackage-content.haskell.org/package/base-4.22.1.0/docs/Control-Exception-Base.html)) **[web]**. If release raises too, its exception wins (read from the source; `generalBracket`'s documentation states the rule) **[web]** | `exceptions`: "Continuation-based monads are invalid instances of this class" ([MonadMask](https://hackage-content.haskell.org/package/exceptions-0.10.12/docs/Control-Monad-Catch.html)) **[web]**. GHC's proposal for continuation primitives leaves it open: "this may cause resource leaks or nonsensical behavior if a continuation is captured but never restored" ([proposal 313](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0313-delimited-continuation-primops.rst)) **[web]** | "existing programs do not account for the possibility of re-entrant IO computations" (the same) **[web]** |
| Haskell ResourceT | `allocate` registers a cleanup; `runResourceT` runs "all registered release actions"; `release` closes early and deregisters ([resourcet](https://hackage.haskell.org/package/resourcet/docs/Control-Monad-Trans-Resource.html)) **[web]**. Newest first, read from the source, not documented **[web]**. Option B′ | as `bracket` | as `bracket` |
| Linear Haskell | A linear `File` must be passed to `closeFile` exactly once ([paper](https://arxiv.org/pdf/1710.09756) §2.3) **[web]** | Types alone don't cover exceptions: "In the presence of non-termination or exceptions, linear functions may fail to fully consume their argument", so `runRIO` "is tasked with releasing any live resource in case of exception" ([proposal 111](https://github.com/ghc-proposals/ghc-proposals/blob/master/proposals/0111-linear-types.rst)) **[web]**. Types on the normal path, a table (option B) on the other | not applicable |
| Cats Effect 3 | `bracket`: "If use succeeds, fails, or is canceled, release is guaranteed to be called exactly once"; `Resource`: "Nested resources are released in reverse order of acquisition", "Outer resources are released even if an inner use or release fails" ([Resource](https://typelevel.org/cats-effect/api/3.x/cats/effect/kernel/Resource.html)) **[web]** | No continuations to drop: cancelling is the runtime's, and the runtime runs the finalizers | not applicable |
| Kyo | `Scope` (was `Resource` until July 2025): "Releases run in reverse registration order"; "A failing release is logged with Log.error and the rest still run" ([kyo-core](https://github.com/getkyo/kyo/blob/main/kyo-core/README.md)) **[web]** | nothing found | Multi-shot, and the documentation says what happens: "A Scope opened around the choice point collects every branch's registrations and releases them once"; the release moves "to the handler holding the continuation, which settles it once where its own region ends" ([kyo-kernel](https://github.com/getkyo/kyo/blob/main/kyo-kernel/README.md), [kyo-prelude](https://github.com/getkyo/kyo/blob/main/kyo-prelude/README.md)) **[web]** |
| ZIO | `Scope`: finalizers run "one after another in the reverse of the order in which they were added"; "When a finalizer dies, the other finalizers still run" ([Scope](https://zio.dev/reference/resource/scope/)) **[web]** | as Cats Effect | not applicable |

Three things to take from this:

- **Nobody with droppable continuations gets the guarantee from a library
  function alone.** Unison documents the leak; Haskell declares the
  combination invalid; OCaml and Koka each added something to the
  language or runtime (`discontinue`; automatic finalization), and each
  still has a documented gap (OCaml: nothing checks that a continuation is
  ended; Koka: `raw ctl`, and a double resume).
- **Resuming twice across an open resource has no good meaning anywhere.**
  OCaml forbids it at run time, Koka closes twice and calls it an open
  problem, Kyo moves the release out to the handler that resumes. Kyo's
  answer is option B: one owner outside the choice, closing once.
- **Where the runtime owns cancellation** (Cats Effect, ZIO, and Linear
  Haskell's `RIO` for exceptions), the guarantee is a table of what is
  open, kept by the thing that runs the program. Newest first, and a
  failing release doesn't stop the others, in all of them.

## 3. The options here

### 3.1 A: a library function over abilities as they are

```
def closing (acquire: () → {Fail | r} h) (release: h → {Fail | r} ()) (body: h → {Fail | r} a): {Fail | r} a :=
  let held := acquire ()
  let outcome := Fail.toResult (() => body held)
  release held
  match outcome with
    | Ok result => result
    | Err why => Fail.fail why

def withFile (name: Text) (body: Nat → {Fail, Files | r} a): {Fail, Files | r} a :=
  closing (() => Files.open name) Files.close body
```

It handles `Fail` around the body, releases, and fails again. All
**[run]**, closing.sw:

- Normal return and a `Fail` in the body: closed once, after the body, and
  the failure carries on to whoever handles it.
- A failing open: nothing to close, and nothing is.
- Nested: the inner one closes first.
- A failing close inside another scope: the outer scope still closes,
  because the close's failure is an ordinary `Fail` passing the outer
  `closing`. The close's failure replaces the body's ("no price" is lost,
  "disk full closing 2" is reported). Haskell does the same; OCaml wraps
  it as `Finally_raised` so it can be told apart; Kyo logs it and keeps
  the body's **[web]**. Ours is the simplest and loses information; a
  second version could join the two messages.
- A handler **inside** the body that resumes twice: closed once. Both
  runs end before the close.
- A handler for another ability, outside `closing`, that doesn't resume:
  **never closed**.
- A handler outside that resumes twice: **opened once, closed twice**, and
  the second run writes to a file the first run closed.

*Guaranteed:* closed exactly once if the only ways out of the body are
returning and `Fail`, and no handler between `closing` and the edge
resumes other than once. *Provable:* yes, it is an ordinary function, and
a law of that shape could be stated over a row of `{Fail, Files}` alone;
not done here, since B's law covers more. *Pure reasoning:* untouched.
*Kernel:* nothing. *Cost:* about a lane-hour with documentation
**[guess]**.

*The hole can't be closed from inside.* `closing` can't catch an ability
it can't name, and a package written later can declare one. It could take
the caller's own catcher as an argument, and the service could convert
its `Throw e` to `Fail` at each scope (Unison's advice); both put the
burden on every call site, and neither helps with a drop.

### 3.2 B: the handler that owns the resources

The program is unchanged, `closing` included. The handler that answers
`Files` keeps the list of open files. It refuses a write or a close on a
file that isn't open, and when the program ends it closes what is left,
newest first. All **[run]**, owner.sw:

- Normal return: as A; the owner has nothing left to do.
- A drop by a handler inside the program: `close 1, left open`, when the
  program ends.
- Two scopes dropped at once: closed newest first.
- A file opened with no scope and forgotten: closed at the end.
- A double resume: one real close. The second run finds the file shut:
  `write that to 1 refused: not open`, `close 1 refused: not open`. Under
  A alone that write went to a file already closed.
- A handle the program made up: refused.

*What it can see:* every operation, so every way out that a handler
inside the program can take. To the owner a drop isn't an event; it is a
program that stopped asking. *What it can't see:*

- **When a scope ended.** A file dropped early in a long program stays
  open until the end (the third test). With one request per program that
  is the request's end, which is fine. With many requests in one program
  the owner must know which request opened what; the scheduler in
  parking/scopes.sw keeps exactly that **[run]**, there.
- **A handler outside it.** Nothing but the runtime is outside `main`'s
  handlers (D4166), so the owner must be the outermost thing, or be the
  host itself.
- **What the program meant to do on the way out.** It can close a file and
  roll back a transaction, because those are its own. It can't write the
  request's closing log line (§3.3).
- **Who to tell when a close fails at the end.** A log line, as Kyo does.

*Guaranteed and proved:* §4. *Pure reasoning:* untouched; the owner is an
ordinary handler, and the law is an ordinary theorem. *Kernel:* nothing.
*Cost:* in a real service the owner is the host's handle table, which
host-abilities.md §4.3 already plans; the sweep at the end is small
**[guess]**. It adds to what is trusted only what that plan already adds.

### 3.3 B′: the owner runs the program's own actions

```
def scope (name: Text): {Later, Log} () :=
  Log.say "${name}: start"
  Later.defer (() => Log.say "${name}: end")
```

`Later.run` collects deferred actions and runs them at its end, newest
first: ResourceT, and ZIO's and Kyo's `Scope`. **[run]**, later.sw: at the
edge, a drop inside it still ends both scopes, in order, and a double
resume inside it ends each once. Further in, with the dropping or
doubling handler outside it, it is skipped or repeated exactly as
`closing` is. So it is B when it is at the edge and A when it isn't, and
what it adds over B is that the actions are the program's code, not the
host's.

That is also its cost. The deferred actions run after a drop, in whatever
state the drop left; they can perform operations, fail, or never finish.
concurrency.md §9 question 2 recommends that no user code runs on the way
out of a cancelled request, and D4168 keeps closing actions for host
resources in the host. With both, nothing in a first service needs B′: a
log scope that didn't end is reported by the runner ("request dropped"),
not by the request.

### 3.4 C: the runtime closes a handle when its last reference goes

Planned in host-abilities.md §4.3: "a handler abandoned because an outer
one threw still releases what it held, with no `finally` in the
language" **[read]**. It is a good plan and it covers the drop promptly:
the dropped continuation is the last holder, and it goes at once
(concurrency.md §4 **[read]**).

Is it enough on its own? Not as the thing a program relies on
**[guess]**, for these reasons:

- **Only for things that are handles.** "Roll this back unless committed"
  works (a transaction handle dying is a rollback). "Write the closing
  log line" doesn't, unless values get user-written code that runs when
  they die, which is running effects at a moment no program text names.
- **"Last reference" is the optimiser's to decide.** Whether a handle
  dies at its last use or at the end of its `let` depends on inlining and
  on which arguments are borrowed. Then a compiler change moves when a
  socket closes or a file lock is released, and the world can see it.
- **A reference can be kept by accident.** A parked request sitting in a
  queue, a closure that captured the handle, a memo table: the file is
  open as long as any of them lives.
- **Not every runner counts.** The JavaScript runner's values are the
  JavaScript engine's; whether it can release at the last reference I
  did not check **[guess]**. host-abilities.md lists "handles can't be
  released promptly from native code" as that stage's risk **[read]**.
- **A failing close has nobody to tell.**
- **It can't be stated.** In the kernel's semantics a value has no count:
  `let x := e` is substitution, and a continuation nobody resumes is an
  argument a function ignored. "Closed when the last reference goes" is a
  sentence about the machine, to be tested, never a theorem about a
  program.

So: keep it, as the way B's owner learns early that a handle is dead. The
sweep at the end is what makes "nothing is left open" true on every
runner, and it is the part with a law.

### 3.5 D: a clause run when a continuation is dropped

```
handle body ledger with
  | return result => result
  | finally => Files.close ledger
```

Koka's design: a clause that doesn't resume first "finalizes" the
continuation, which unwinds it, running each `finally` inside **[web]**.

*Guaranteed:* closing at the drop, by the program's own code, for a drop
by a clause that never mentions `resume`. Not for a continuation that is
kept and then forgotten, which is Koka's `raw ctl` case and is exactly
what a parked request is. So D would not cover the drop that matters most
to a service, and B would still be needed. Not for a double resume
either: closed twice.

*What it does to pure reasoning.* Today an effectful computation is a
tree of operations (`Effect.Comp`, docs/core.md "Abilities" **[read]**),
a handler is a fold over it, and a clause that ignores `resume` is a
function ignoring an argument. For a drop to run code, a drop must be
something that happens: every operation's continuation gains a second way
in ("you are being unwound"), every bind passes it on, and every handler
gets a clause for it, written or implied. The statement "this clause
doesn't resume, so the rest of the program doesn't matter" stops being
true, and that statement is what makes `Fail` and `Throw` easy to reason
about. Every existing theorem about a handler would have a new case.

*Kernel:* nothing in the kernel itself, since effects are data there. But
`Effect.Comp` and the row eliminators are pinned by hash and have
shortcuts in the machine (docs/core.md **[read]**), so in practice: the
prelude's effect types, the translation in `crates/elab/src/effects.rs`,
both runners' handler dispatch, and the pins. *Cost:* a design paper,
then weeks of lanes, and a cost on every operation performed **[guess]**.

### 3.6 E: types

Two different things go by this name.

**A continuation answered at most once, or exactly once.** At most once
removes "closed twice" at compile time (OCaml checks it at run time).
Exactly once would remove the drop too, but `Fail`'s and `Throw`'s
handlers are drops, so it can't be the rule for every handler; it would
have to be a mark on an ability ("its handlers resume exactly once"), and
`closing` could then demand that every ability in its body's row but
`Fail` carries the mark. Koka has the distinction between operations that
always resume once and general control operations (from memory, not
checked for this paper **[guess]**). That is a real design: a new
property of abilities, checked at every handler, visible in rows.
[consume-once.md](consume-once.md) found that "use once" for arrays can
live in the elaborator because a copy keeps the meaning **[read]**; a
continuation has no such fallback, so this one is a rule that refuses
programs. And linear types still need a table for the failure path:
Linear Haskell's `RIO` keeps one **[web]**.

**A resource that can't leave its scope.** `withFile` could give its body
a handle whose type mentions a type variable only the scope knows, as
Unison's `mutable.Scope` and Haskell's `ST` do, so the handle can't be
returned or stored outside. That is a library technique here, needing
nothing new **[guess]**, not run. It prevents use after close; it doesn't
close anything. B's run-time refusal gives the same protection later and
louder.

## 4. The law

For option B, in owner.sw **[run]**. A program whose only remaining
ability is `Files` is, to the handler, a tree: `Script a` is `Done`, or
an `Open`, `Write` or `Close` with the rest of the program. `script`
turns any `() → {Files} a` into one; `own` is the owner, written over the
tree; `owning prog` is `own (script prog)` from nothing open.

```
theorem Script.closesWhatItHolds ∀ (s: Script a) (open: List Nat) (next: Nat) (log: List Text):
    (own s open next log).closed = (own s open next log).opened + open.length

theorem balanced ∀ (prog: () → {Files} a): (owning prog).closed = (owning prog).opened
```

`closed` counts real closes: one by the program on a file that was open,
or one by the owner at the end. A refused close counts nothing. So
`balanced` says: **opened as often as closed, for every program, under
any handlers at all inside it**. No list of permitted handlers is needed,
because whatever `Throw`, time limit or twice-resuming handler the
program contains has already turned into which operations the tree holds
by the time the owner sees it. The first theorem is the induction: from
any point, the rest of the program closes what it opens from there plus
what it already held.

What the law doesn't say:

- That each file is closed exactly once, by number. It is true by how
  `own` is written (a close is real only for a file on the open list, and
  takes it off), but the theorem counts and doesn't name.
- Anything about a program that doesn't end. `own` only answers for one
  that does.
- Anything about when. "Closed by the end" is the whole claim.
- Anything about the real host. The model is a Stitchwort function. The
  host's table would be trusted code, with this statement as its
  conformance test (real against simulated, as host-abilities.md plans
  for files and sockets **[read]**).

## 5. Could "closed on drop" be stated at all?

Not as a fact about the dropped thing. A dropped continuation is a value
nobody used; the semantics has nothing to say about a value nobody used,
and that is a property worth keeping, since it is why a handler that
ignores `resume` is trivial to reason about (§3.5).

It can be stated as a fact about what the program asked for: the tree of
operations it performed contains an open and no matching close, and the
handler of those operations acts on that. This is the only form that
needs no change to the meaning of handlers, and it is the form §4 proves.
C states it about the machine instead (testable, not provable), and D
changes the semantics so that a drop is an event (provable, at the price
of every other proof about handlers).

## 6. Recommendation

Build, for a first service:

1. **`closing` in std**, and the convention that a resource's library
   offers `with…` built on it and no bare open and close pair for
   application code. Named `closing` here; the name is easy to change.
2. **The host's handle table as the owner** (host-abilities.md §4.3, its
   stage 3): closing at the last reference as planned, a use or close
   after close answered with an error as planned, **and a sweep**: what
   is still open when the program ends is closed, newest first, with a
   log line for each, and for a failed close. When requests share a
   program, each handle is noted against its request and swept when the
   request ends or is dropped, as the scheduler in parking/scopes.sw does
   for transactions.
3. **Transactions as handles**: begin gives one, commit closes it, and
   closing it any other way (the sweep, the last reference) rolls back.
4. **The law as the host's test**: the model in owner.sw against the real
   table, on scripts that drop and double.

This doesn't close off the rest. B′ is a std addition on top. D and E are
language designs that B neither needs nor blocks; with either, the sweep
would simply find less to do.

Leave, and what would change that:

| Left out | Needed when |
|---|---|
| B′, the program's own actions after a drop | something must happen on the way out that the host can't do for you: a compensating call to another service. Until then the caller does it after the scope returns |
| A second `closing` for `Throw e`, or one taking a catcher | prompt closing on a thrown error matters, for instance a pool of two connections held until the request ends |
| A lint: an open with no `closing` around it | the first leak found in review |
| D, `finally` in handlers | never, on present evidence: it misses parked requests and costs every proof |
| E, a mark for abilities whose handlers resume exactly once | double resumes around resources turn out to be common. Today the only such handler planned is `Task.both` (concurrency.md §1.4), and its copies would share the request's handles under one owner |
| E, handles that can't leave their scope | use-after-close errors show up in practice |

## 7. Questions for Matt

1. **Start with A and B, and nothing in the language?** *Recommend yes.*
   What you'd see: `Net.withConnection address (connection => …)` closes
   as the block ends or fails with `Fail`; anything else that leaves the
   block (the service's own `Throw`, a time limit) leaves the connection
   to be closed when the request ends, with a log line saying it was left
   open. The cost of saying yes: between a throw and the request's end the
   connection is still open, and nothing a program writes can shorten
   that except converting the error to `Fail` at the scope. The
   alternative is D first, a language change of weeks that still needs B
   for parked requests.
2. **When a request is dropped or leaves a scope by a route `closing`
   can't see, does any of the program's own code run?** *Recommend no,
   for now:* only the host's fixed actions (close, roll back) and its log
   line. This matches concurrency.md's question 2 if that is answered
   "dropped". Saying yes means building B′ (`Later.defer`) into std now
   and deciding what a deferred action may perform and what happens when
   it fails or doesn't finish.

Not questions: the name `closing`; that a close's failure replaces the
body's; newest first. All are easy to change later.

## 8. What I couldn't verify

- The web quotes were gathered by two research agents through a fetch tool
  that summarises pages, so the short quotes in §2 are fragments and are
  worth a spot check before being repeated elsewhere. The Koka technical
  report and the Linear Haskell paper were read as text.
- Not documented, read from source instead: that Haskell's `bracket`
  lets a failing release replace the body's exception; that ResourceT
  releases newest first.
- Effekt: the two OOPSLA papers on capabilities and the body of the 2025
  dynamic-wind paper were not reached. "No `finally`" rests on three
  documentation pages not mentioning one.
- Koka: the number `initially` is passed on a second resume; and the
  split between operations that always resume once and control
  operations, which §3.6 gives from memory.
- Unison and Kyo: nothing found on a double resume (Unison) or on a
  continuation never resumed (Kyo).
- Here: how the JavaScript runner would release a handle at its last
  reference; when the optimiser lets a value die; the cost figures. All
  marked **[guess]**.
- The region technique of §3.6 and a law for `closing` alone were not
  written.
