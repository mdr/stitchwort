# Proving through handlers: a helper's fact, used under any stack

**Status:** a paper with measurements (SW-7720, 23 December 2026, Fable),
following finding 1 of [proving-a-service.md](proving-a-service.md).
Nothing in the compiler or the library is changed.

Labels: **[run]** I ran it today with the compiler of tonight's `main`
(e31688882b) and this branch's library; the samples and the script that
re-runs them are in [proving-through-handlers/](proving-through-handlers/).
**[read]** from this repository. **[web]** a public page, opened on
23 December 2026 by a research agent and listed in §4. **[guess]** an
estimate with nothing run behind it.

## 0. The page that stands alone

**The correction first.** The earlier paper said the theorem "any request
`authenticate` turns away changes nothing" could not be proved without
reshaping the program. That was wrong. It is proved, for `layered.sw`
unchanged, in ten lines, with a tool we already have **[run]**:

```
theorem turnedAwayChangesNothing ∀ (world: World) (request: Request) (error: ApiError)
    (turnedAway: whoIs request = Err error):
    answer world request = (world, error.toResponse) ∨ answer world request = (world, notFound.toResponse) :=
  match request.method, request.path with
    | Post, ["parcels"] =>
      Inl (match reify (() => authenticate tokens request) with
        | return user => cases
        | Throw.raise raised, _ => cases)
    | Get, ["parcels", id] => …the same…
    | _, _ => Inr byComputing
```

`match reify (() => authenticate tokens request)` says: don't look inside
`authenticate`; split on what it *did*. Its type is `{Throw ApiError}
UserId`, so it either returned a user or threw an error, and those are the
two clauses. In each, every call of `authenticate` in the goal, under
whatever handlers, is replaced by that outcome, and the rest computes. The
row is the fact; the proof never opens the helper.

**What went wrong before.** I gave the goal to `cases`, which splits what
a goal is stuck on. It went *into* `authenticate`, met the text pattern
`"Bearer " ++ token`, which tests the header one character at a time, and
spent its 20 million steps on the header's characters. Its error then
advised making a `match` inside `authenticate` a local `def`: a change to
the program, which is the thing Matt's rule forbids. The tool for the job
existed, nothing pointed to it, and the advice pointed the wrong way.

**What else it proves.** With the same move, two more theorems a service's
owner would want, both for `layered.sw` unchanged **[run]**:

- *A booking that isn't answered 201 stores no parcel* (turned away, a bad
  body, a weight refused, the courier refusing): 17 lines, three nested
  splits, one per helper on the way (`authenticate`, `Booking.fromJson`,
  `Weight.parse`). This is the "failed step leaves half the work done"
  class the earlier paper left unrun. With the bug put back (the parcel
  stored before the courier is asked) the compiler refuses it, with the
  stored parcel in the goal.
- *A GET changes nothing, whoever sends it*: 3 lines.

**Where it stops.** `match reify` splits on the *first* thing a
computation does. For a helper that can only throw or fail, the first
thing is everything, so one split is the whole story. For a helper that
is answered and carries on (it reads the parcel table, then decides), one
split is not enough: that needs a law for the handler, "running `t` then
`k` is running `t`, then `k` from where `t` left off". Such a law can be
written today, by hand, by induction: 17 lines for the parcel table's
handler **[run]**, on the pattern of the library's `State.runThen`. It is
one law per handler, never one per helper, which is also what every
system in §4 arrives at. Writing it by hand for each stack of handlers is
the cost worth removing.

**What to build** (§5), smallest first:

1. **Make the existing tool findable.** `cases` running out of budget
   inside an effectful helper should say "split on what it did: `match
   reify (() => authenticate tokens request)`", and stop advising a
   reshaped program. The guide gets a page. Small.
2. **Library laws**: `Fail.isItsResult` (a computation that can only fail
   is its result, failed again), a `Throw` ability in the library with the
   same law, and the "then" law for `Fail` and `Throw` beside `State`'s.
   An hour or two.
3. **`cases` splits a closed-row helper by its outcome** instead of
   unfolding it. Then the three theorems above lose their `match reify`
   lines and read as the stranger theorem does. A day [guess].
4. **The "then" law derived for a handler**, so a helper that reads and
   goes on is proved once in isolation and used anywhere. This is stage R3
   of proof-reification.md (`induction reify`), deferred in October "when a
   proof needs it". Services are that proof. Design first.

No kernel change in any of it.

*Since built (SW-7728):* 1, and the two `isItsResult` laws of 2
(`Throw.isItsResult`, `Fail.isItsResult`, in the library; `Throw` and its
"then" law, `Throw.toResultThen`, were already there by then). The message
comes in two places: where `cases` stops at a `match` inside the helper,
and where it has taken the call itself apart as data
(`examples/reject/cases-stuck-in-helper.sw`,
`examples/reject/cases-splits-helper-call.sw`).

| Theorem | Before this paper | Today, by hand **[run]** | After stage 3 [guess] |
|---|---|---|---|
| Turned away changes nothing | not proved | 3 + 4 statement, 10 proof, 2.2 s | 5 proof: an arm a route |
| A refused booking stores nothing | not tried | 3 statement, 17 proof, 3.4 s | 4 proof |
| A GET changes nothing | not tried | 2 statement, 3 proof, 1.7 s | 2 proof |

## 1. What blew up, step by step

The statement, from
[proving-a-service/stuck/unknown-caller.sw](proving-a-service/stuck/unknown-caller.sw):
`caller request = None → answer world request = (world, 401) ∨ … 404`,
where `caller` runs `authenticate` under one handler and `answer` runs the
whole service under four. In the arm for `POST /parcels`, all **[run]**:

1. **The goal.** After the route is known, both sides compute until they
   reach `authenticate`'s body, which is stuck on
   `request.headers.lookup "authorization"`. The goal is `foldComp … world
   = (world, …)`, 1,600 characters, with the body's `match` inside it
   four folds deep.
2. **`cases`** splits what the goal is stuck on, innermost first:
   `request.headers` (a list: empty, or a head and a tail), then the
   head's name against `"authorization"` character by character
   (`head✝ == 'a'`, …), then the lookup in the tail, again. It never
   reaches the question that matters. `E-CASES-BUDGET` after 20 million
   steps, 19 s.
3. **Split by hand on the lookup**, `match request.headers.lookup
   "authorization"`: the `None` arm closes by computing. In the `Some
   header` arm the goal is stuck on `header.chars`: the pattern `"Bearer "
   ++ token` is compiled to a test of seven characters, and
   `header.stripPrefix "Bearer "` is not what the goal holds
   (`W-MATCH-NOT-FOUND`). `cases` there runs to the budget again.
4. **`byFacts`** never splits, so it has nothing to work with: "left open:
   `foldComp … world = (world, …)`", nearest fact `turnedAway`.
5. **`match reify (() => authenticate tokens request)`** in the same arm:
   two clauses. In `return user` the hypothesis computes to `Some user =
   None` and `cases` closes it by contradiction; in `Throw.raise raised,
   _` the service computes to `(world, raised.toResponse)`. Done.

Step 5 works because `reify` generalises the *call*, as a `match` on any
expression does, wherever the goal holds it, and the goal holds it once
per handler stack it runs under, each a fold of the same computation
**[read: docs/syntax.md, "Proofs about effectful code"]**.

One thing did change between the statements. The stuck one concluded
"answered 401", which needs "`authenticate` throws nothing but
`unauthorized`": a fact about the helper's inside, and that one I
couldn't prove when this was written (`cases` does it since SW-7731)
([stuck/only-unauthorized.sw](proving-through-handlers/stuck/only-unauthorized.sw)):
it has to go through the text pattern. The proved one concludes "answered
with `authenticate`'s own error", which is the better statement: it
doesn't break when somebody adds a 403. The inside fact is a gap about
text patterns in proofs, not about handlers (§6, finding 3).

**The lemma that closes it by hand**, asked for in the brief: there are
two, and both are written and checked
([handlers-proofs.sw](proving-through-handlers/handlers-proofs.sw)).

- None at all, with `match reify` at the call (above).
- Or one general law, 4 lines of proof, about no helper in particular:

  ```
  theorem Throw.isItsResult ∀ (prog: () → {Throw e} a): prog () = Throw.ofResult (Throw.toResult prog)
  ```

  "A computation that can only throw is its result, thrown again." It is
  an equation between computations, so `rewrite` carries it into any
  context: `rewrite Throw.isItsResult (() => authenticate tokens request)
  then cases` is the whole proof of the GET theorem. The premise is the
  row and nothing else.

## 2. What a helper's fact should look like

Three kinds of helper, by what their row allows.

**A. It can only stop** (`{Throw e}`, `{Fail}`, `{Abort}`): `authenticate`,
`Booking.fromJson`, `Weight.parse`. *The row already says everything about
its operations*, and we do use it: `match reify`'s clauses are the row's
operations, and `E-NONEXHAUSTIVE` if one is missing. The fact is "it is
its result" (`isItsResult`), true of every such computation, proved once
per ability. Nothing is written per helper. If the owner wants more (what
the result satisfies), that is a statement about `whoIs request`, a plain
value, proved with no handler in sight. *Provable today, once and for all*
**[run]**.

**B. It is answered and goes on, and every answer comes from a handler we
know** (`{Parcels}`, `{State s}`): a helper that looks a parcel up and
then decides. Its outcome in isolation is "the world afterwards and the
result" under that handler. Carrying it into a context needs the
handler's sequencing law:

```
inTable world (() => k (t ())) = (let (mid, x) := inTable world t; inTable mid (() => k x))
```

Proved today for the parcel table **[run]**: `inTableThenTree`, by `match
reify` on `t` with recursion on its tree (`Effect.AlwaysTree`), one
clause per operation, 17 lines. The library has the same for `State`
(`State.runThen`) and for `Fail` (`Fail.toResultThen`) **[read]**. A
"reads only" fact is then ordinary: `(inTable world helper).fst = world`.

**C. Its row is open, or mixes the two** (`{Fail | e}`, `{Parcels, Throw
ParcelError}`): `ParcelService.show`, anything polymorphic. `match reify`
refuses an open row (`E-REIFY`) **[read]**. For a closed mixed row it
splits on the first operation, and the service's proofs here got through
`ParcelService.show` and `book` by computing, because the fake handlers
are concrete and `cases` could split the table. That won't last as
services grow.

On the brief's three candidate forms:

- *Outcomes in isolation, carried in by a general law.* Yes: this is A and
  B, and it works. The law is per ability (A) or per handler (B).
- *A statement of which operations it performs.* Not needed for A (the
  row is that statement). For B and C it is what a "reads only" or "never
  inserts" fact would be: `Effect.Always` generalised from results to
  operations, `Effect.Only allowed post computation`. I did not build it.
  It would pay for itself only with a law per handler that consumes it
  ("under the table's handler, a computation that only finds leaves the
  table as it was"), so it is the same per-handler cost as B with a
  second vocabulary. I'd take B's equation and not add the predicate.
- *Something the row already tells us and we don't use.* "A row without
  `Parcels` can't store" is true of every computation, and should be one
  theorem: handling an ability a computation doesn't have changes nothing.
  The library has it only for the empty row (`Effect.translateNoOp`)
  **[read]**. The general one is an induction like `Effect.foldCompBind`'s
  [guess: 15 lines in `Effect/Laws.sw`]; getting it applied to source
  terms without the user naming `foldComp` is the real work, and belongs
  with stage 4.

## 3. Three theorems, in full

All in
[handlers-proofs.sw](proving-through-handlers/handlers-proofs.sw),
checked after `layered.sw` and the earlier paper's `parcels-proofs.sw`,
neither changed; `check.sh` re-runs it. **All [run].**

| Theorem | Helpers split | Statement | Proof | Check |
|---|---|---|---|---|
| `turnedAwayChangesNothing` | `authenticate`, once a route | 3, and `whoIs`, 4 | 10 | 2.2 s |
| `refusedBookingStoresNothing` | `authenticate`, `Booking.fromJson`, `Weight.parse` | 3 | 17 | 3.4 s |
| `readsChangeNothing` | `authenticate`, by the law | 2 | 3 | 1.7 s |
| `Throw.isItsResult` for the sample's own `Throw` (the library now has it for its `Throw` and for `Fail`, SW-7728) | any | 1, and two definitions, 8 | 4 | 3 ms |
| `inTableThenTree`, `inTableThen` | any `{Parcels}` | 4 + 2, and `inTable`, 1 | 13 + 1 | 98 ms |

The bug put back for the second: in `ParcelService.book`, a parcel
inserted before `Courier.quote` is asked. The service's two tests don't
see it (neither books to Rockall and then counts parcels). The compiler:
"goal: `[{ owner = …, pence = 0 }] = []`", in the case
`chars = ['R', 'O', 'C', 'K', 'A', 'L', 'L']`
([bug-half-done.out](proving-through-handlers/bug-half-done.out)). Right,
and in the checker's words, not the owner's: the search through handlers
(SW-7718) is what would say "a booking to ROCKALL stored a parcel".

Each of these theorems costs 1.7 to 3.4 s, since every case runs the whole
service in the kernel; four of them are 9 s of a file's check. That is
the earlier paper's finding 7 getting worse, and it is not this paper's
subject.

## 4. What others do

Only what bears on "prove a helper's fact once, use it under any
handlers". **All [web]**, read by a research agent; "not verified" where
it could not open a source.

| System | The reusable fact | Through sequencing | Through a handler | Tactic? |
|---|---|---|---|---|
| Interaction trees (Rocq) [1] | `t ⤳ Q` (`has_post`): every result satisfies `Q`. The tree's type already says which events | `has_post_bind` | `interp_bind`: interpreting a sequence is sequencing the interpretations; "interpreters are monad morphisms, a fact that enables proofs by rewriting" | rewriting only |
| Swierstra and Baanen, predicate transformers for free monads [2] | `pt program P`, a fold with one transformer per command | `compositionality: pt (c >>= f) P ≡ pt c (wp f P)`, "for any predicate transformer semantics defined as a fold" | one soundness lemma per handler | none |
| Plotkin and Pretnar; "Fusion for free" [3] | equations on the tree | a handler is the fold the free model induces, so it commutes with sequencing by construction | fold fusion | none |
| Hazel, a separation logic for handlers [4] | `ewp e ⟨Ψ⟩ {Φ}`: the protocol `Ψ` says which effects and what replies | the bind rule, for contexts with no handler frame | the handlee is proved once against `Ψ`; each handler separately proves it implements `Ψ` | Iris proof mode |
| Lean 4, `Std.Do` and `mvcgen` [5] | a Hoare triple `⦃P⦄ x ⦃Q⦄`, marked `@[spec]`, with one postcondition for the result and one per exception layer | `wp` is a monad morphism | tied to the monad stack the triple is stated in | yes; the reference says `mvcgen` is superseded by `vcgen` |
| F*, Dijkstra monads [6] | the function's type, `PURE a wp` | `bind_wp`, discharged by SMT | one interpretation per effect, fixed | none (SMT) |
| Koka; Biernacki et al.; Zhang and Myers [7] | the row: "typed without `exn`, it will never throw an unhandled exception" | row unification | parametricity of effect polymorphism, proved by logical relations | none |

What I take from it:

- **Everyone who handles effects by folding gets the sequencing law for
  free and pays one lemma per handler, none per helper.** We are in that
  family: `Effect.foldCompBind` is the fusion law **[read]**, and
  `State.runThen` is a per-handler lemma. Our gap is that the per-handler
  lemma is hand-written.
- **Rows give "at most these operations" and no more.** That is exactly
  what kind A needs and all it needs.
- **Lean's and F\*'s specs are tied to one interpretation.** A triple for
  `authenticate` in one monad stack is restated for another. Our equation
  between computations isn't: it is about the tree before any handler.
  That is a real advantage of the design we have, worth keeping.
- **Hazel's protocol** is the shape a "facts about any law-abiding
  handler" answer would take, the question the earlier paper put to Matt
  and he ruled "fakes first". Nothing here needs it.

Sources. [1] arxiv.org/pdf/1906.00046; DeepSpec/InteractionTrees,
`theories/Props/HasPost.v` and `theories/Interp/InterpFacts.v`. A lemma
pushing `has_post` through `interp` for every handler: not verified. [2]
webspace.science.uu.nl/~swier004/publications/2019-icfp-anne.pdf. [3]
arxiv.org/abs/1312.1399 (abstract); lirias.kuleuven.be/retrieve/322544.
[4] devilhena-paulo.github.io/thesis/de-vilhena-thesis.pdf, chapter 2;
iris-project.org/pdfs/2026-popl-blaze.pdf. [5]
lean-lang.org/doc/reference/latest/The--mvcgen--tactic/Predicate-Transformers/.
A worked spec for a throwing function: not verified. [6]
fstar-lang.org/tutorial/book/part4/part4_pure.html;
arxiv.org/abs/1903.01237 (abstract only). [7] ar5iv.arxiv.org/html/1406.2061;
ii.uni.wroc.pl/~ppolesiuk/papers/popl18.pdf;
cs.cornell.edu/andru/papers/tunnel-eff. Effekt: not verified.

## 5. Recommendation

Library and messages first; a tactic change only where the tool exists
and isn't reached; the one piece of design last, with a stop rule.

| Stage | What | Size (agent time) | Stop rule |
|---|---|---|---|
| 1 | **Say it.** `E-CASES-BUDGET` and `E-CASES`, when the goal is stuck inside a call of an effectful definition with a closed row, name the call and offer `match reify (() => …)` with its clauses written out. Drop the "make it a local `def`" note there. A section in the proving guide and the language guide: "a helper you don't want to open" | 1 to 2 h | none: it is a message |
| 2 | **Library laws.** `Fail.isItsResult`, `Abort`'s twin; a `Throw e` ability in the library (every service sample defines its own) with `toResult`, `ofResult`, `isItsResult`, `toResultThen` | 1 to 2 h | none |
| 3 | **`cases` splits a helper by its outcome.** Where the goal is stuck inside a call whose row is closed and can only stop (kind A), `cases` does the `reify` split before it would unfold the call. Other tactics unchanged. Check: the three theorems of §3 with their `match reify` lines deleted | 4 to 8 h [guess] | if it makes any existing `cases` proof in std, `tools/fmt` or `aoc` slower or fail, make it opt-in (`cases reify`) and stop |
| 4 | **The sequencing law for a handler, derived.** A design note first: stage R3 of proof-reification.md (`induction reify`, then open rows), or a derive that writes `…Then` for a handler from its clauses, as `inTableThenTree` is written. Then the general "an ability a computation doesn't have" law | note 2 to 3 h; build unknown | build it when a service theorem needs a kind B or C helper that computing can't get through. None of the three here did |

What I would not build: a predicate over operations (`Effect.Only`), an
`mvcgen`-style condition generator, or anything in the kernel. The
equation-between-computations form already carries a fact under any
handlers, by `rewrite`, and that is the property the other systems work
to get.

## 6. Findings worth tickets

1. **`cases` advises reshaping the program.** Its note "make it a local
   `def` in its arm" appears on every failure near `authenticate`'s
   `let … else`. Where the stuck term is inside an effectful helper with a
   closed row, the advice should be `match reify`. (Stage 1.) Reproduce:
   `check.sh`, `stuck-unknown-caller`.
2. **A hypothesis rewritten with `rewrite … at h then` couldn't be matched
   on** beside a term it now mentions: `E-MATCH-MOTIVE`. It can since
   SW-7730: a `match` that only carries the hypothesis along (its pattern
   is `_` or its own name) refines it in each alternative
   ([stuck/rewritten-hypothesis.sw](proving-through-handlers/stuck/rewritten-hypothesis.sw),
   which now stops only at its `?`). It was why the booking theorem uses
   `match reify`, which refines hypotheses itself, and not the two laws.
3. **A text pattern is opaque to proofs.** `"Bearer " ++ token` compiles
   to a test of `header.chars`, seven characters deep; a `match` on
   `header.stripPrefix "Bearer "` doesn't find it, and nothing says the two
   agree. So "what `authenticate` throws is `unauthorized`" was unproved
   ([stuck/only-unauthorized.sw](proving-through-handlers/stuck/only-unauthorized.sw)).
   Since SW-7731 `cases` proves it: where its usual tries fail, it goes
   into the helper's call and takes the text apart one character at a time.
   A `match` on `stripPrefix` still doesn't find the pattern.
4. **`cases` on `Weight.parse`** fails with `E-MATCH-MOTIVE`: this is
   SW-7719 (`if h:`) again, met in the booking theorem and avoided by a
   third `match reify`.
5. **The library has `Fail.toResultOrFail` and not its converse**, and no
   `Throw`. (Stage 2.)
6. **Proving-a-service.md's finding 1 and its §0 are wrong** as written:
   the theorem is provable today. That paper should get a line pointing
   here.

## 7. Questions for Matt

None. Stages 1 to 3 change no syntax and narrow nothing; stage 4 starts
as a note, which will have its own.

## 8. What I couldn't verify, and didn't do

- I read the summaries and statuses of proof-reification.md,
  effectful-let-facts.md, proof-walk-step.md, walk-runs.md and
  functional-induction.md, not every section. None turns this down:
  proof-reification.md deferred induction and open rows to "when a proof
  needs it"; effectful-let-facts.md's specs (`Effect.Always`) are about
  results, and are the "what the result satisfies" half of kind A.
- No helper of kind B or C was proved in isolation and then *used* in a
  service theorem: `inTableThen` is proved and not applied. The parcel
  service has no such helper that computing couldn't get through.
- The "ability a computation doesn't have" law is not written.
- Stage 3's and 4's sizes are guesses. Times are one run on a busy
  machine.
- The web sources were opened by a research agent, not by me; its "not
  verified" marks are kept.
