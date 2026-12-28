# Rattle (Anthropic's verified Rust-like language): what it is, and what to borrow

**Status:** research note, paper lane SW-9020, 28 December 2026. Matt asked: "Have a Fable lane
do a review of the new Rattle language from Anthropic (https://rattlelearn.com/) looking for any
ideas we might adopt in Stitchwort". Nothing was built or run, on either side.

**Sources.** The repository [anthropics/rattle](https://github.com/anthropics/rattle), read from
a shallow clone at its only commit, `3237c149` ("Initial release", 17 Dec 2026), plus GitHub's
API for dates and counts; and [rattlelearn.com](https://rattlelearn.com/), read through a
summarising fetch. Marks: **[doc]** Rattle's own documentation says so and I read the file;
**[code]** I read the source file; **[claim]** its makers say so and I found nothing that checks
it; **[site]** RattleLearn says so; **[repo]** our own code or docs, by path. Rattle links are to
`main`, which has one commit.

**Two corrections to the request.** Rattle is Anthropic's: the licence line is "Copyright 2026
Anthropic PBC", Apache 2.0, in the `anthropics` organisation **[doc]**. RattleLearn is not: it is
"an independent community tutorial", "Not affiliated with or endorsed by Anthropic" **[site]**. So
the teaching site tells us how one outside reader chose to teach Rattle, not how Anthropic does.

## 1. In ten lines

1. Rattle is a Rust-like systems language in which a function carries a contract (`requires`,
   `ensures`), and the build fails until every contract is proved **[doc]**.
2. Contracts and proofs are written in a second language, AnTT, a new proof assistant that
   ships in the same repository. Proofs are carried down to the bytes of an x86 Linux
   executable by a compiler that is itself proved **[doc]**.
3. It is a research preview: "Not maintained and not accepting contributions", "not security
   audited", one commit, x86-64 Linux only, four to six hours to build the compiler **[doc]**.
4. It is built for AI models to write. The README's reason for the language is that proofs
   matter "when LLMs write most code", and it ships two agent skill files **[doc]**.
5. Its aim is far from ours: memory-unsafe, fast systems code proved against a model of the
   processor. Ours is a small, total functional language with proofs in the same language.
6. **Is there something to borrow? Very little in the language, and a little in how it reports
   trust.** Most of what Rattle does that fits us, we have or have planned: named below with
   the ticket.
7. Rattle's most useful pages for us are its honest ones: where its false verdicts came from.
   Its makers report that over half came through the proof cache, and that every attack on
   "what a contract means" found a statement that said less than it read **[claim]**.
8. Two ideas follow from that and are worth doing: `audit` says how much of its verdict came
   from the cache unchecked (which also settles an open trust ticket of ours, SW-2673), and one
   lane attacks our statements the way Rattle's agents attacked its contracts.
9. Two smaller ones: keep one list of known holes current, and add "break it" exercises to the
   guide's proof chapters, some day.
10. Rattle's own open questions list things we already have: one effect system, and contracts a
    reader can read because they are written in the program's language.

## 2. Rattle in brief

### Main ideas

**A contract on each function, in a second language.** The text in a clause's braces is an AnTT
proposition; it never runs. Each caller must prove the `requires`
([README](https://github.com/anthropics/rattle#overview)) **[doc]**:

```rattle
#[total]
pub fn at(&self, index: usize) -> &T
    requires { index < length self.now }
    ensures { specs.IsAt self.now index result.now }
{
    unsafe { &*self.buffer.as_ptr().add(index) }
}
```

Clauses can't call Rattle functions, so a crate keeps a vocabulary for its contracts in a
`specs/` folder, in AnTT. Where a contract needs a function of the program, the function is
written twice; the verified-compiler example calls the copies "twins" and says "We admit that
this duplication is a little ugly"
([exprc README](https://github.com/anthropics/rattle/blob/main/rattle/examples/exprc/README.md)).

**Code, specifications and proofs in separate folders.** `src/`, `specs/`, `proofs/`. The point
is what a reviewer must read: "To learn what a crate promises, you only need to read its
contracts, its `specs/`, the definitions that they import, and its Bazel file"
([guide](https://github.com/anthropics/rattle/blob/main/rattle/docs/GUIDE.md)). A proof can't
contain a hole or declare an axiom, and nothing in `specs/` may name anything in `proofs/`
([threat model](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md)).

**The compiler writes the list of goals; a default tactic tries them all.** For each function
the compiler generates a record type with one field per goal, and names the facts known at each
point after the code (`known.if-x-y.branch`, `known.push.ensures.value`). A crate names one
default tactic and its lemmas; the author answers only what that leaves
([skill file](https://github.com/anthropics/rattle/blob/main/skills/rattle/SKILL.md)) **[doc]**:

```antt
pub ruleset default_tactic = (auto, append-nil, append_assoc)

pub find-returns-clause-miss {𝓁} : find-returns-clause-miss-goal {𝓁}
find-returns-clause-miss known _ i found = grind (elements, known.loop-i.invariant i)
```

**Operators are proof duties.** `a + b` needs a proof that it doesn't overflow, `a[i]` that `i`
is in bounds, a float operation that the result isn't NaN. Nothing is checked at run time. A
"Rust dialect" switches this off file by file (overflows panic instead), so existing Rust code
can start with a proof of memory safety only.

**What a function may do is a set of marks, not one system.** No mark: no undefined behaviour,
may panic or loop. `#[never_panics]`. `#[total]`: no panic, terminates, no IO. `#[unconfined]`:
any IO. Contracts on IO talk about the log of system calls, and an `always` clause holds at
every moment of a program that may never end
([cat](https://github.com/anthropics/rattle/blob/main/rattle/tests/programs/cat/src/main.rt))
**[code]**. The README's first open question is whether to "unify these with an effect system".

**Linear types by default**, with `Drop` and `Copy` as opt-outs; numbered lock levels to prove
a program free of deadlock; pinning in the language; proved inline assembly and SIMD **[doc]**.

**Proofs reach the executable.** Contracts are proved about the compiler's intermediate form;
each backend pass is proved to keep its meaning, down to a formal model of x86 and Linux. The
front end (source to intermediate form) is trusted, and the threat model says it "silently
miscompiles some programs" **[doc]**.

**A very frank account of trust.** The threat model lists what a verified build guarantees,
what is trusted, known holes, and how it was attacked. AnTT says of every check what it took on
trust from its cache, and has a second checker, `antt-core`, that links no elaborator and
checks finished terms again
([what "accepted" says](https://github.com/anthropics/rattle/blob/main/antt/docs/what-accepted-says.md),
[antt-core](https://github.com/anthropics/rattle/blob/main/antt/docs/core-checker.md)) **[doc]**.

### Ecosystem

- **Maker and state:** Anthropic PBC; Apache 2.0; repository created 17 Dec 2026 with one
  commit; 34,088 stars, 2,925 forks, 742 open issues and pull requests (GitHub API, 28 Dec).
  Of the twelve most-commented, one was a technical question (how to measure verification
  coverage); the rest were jokes and protest pull requests. I found no announcement on
  anthropic.com (one search).
- **How it was written:** the threat model says of AnTT's kernel and elaborator that "AI agents
  wrote it in December 2026", and "No person has read it line by line"
  ([details](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL_DETAILS.md#how-it-has-been-tested))
  **[doc]**.
- **Tools:** Bazel drives everything; no package manager or registry. `bazel run NAME.dev`
  rechecks only what changed. AnTT has a language server, a formatter, and tree-sitter and
  TextMate grammars **[doc]**. I saw no editor support for `.rt` files and no playground.
- **Speed of feedback:** building the compiler "takes four to six hours" and 32 GiB; the first
  build of a program checks the library, "about 5 minutes on 12 cores"; a small crate's
  incremental check "takes seconds" **[doc]**. "10x faster debug builds than Rust" and "less
  than 100ms from an edit to a binary" are stated as aims **[claim]**.
- **Library:** a Rust-shaped `core` and `std`; "All but a few modules of the library are proven
  safe, but most of it doesn't have functional contracts yet" **[doc]**.
- **Demos:** a proved compiler for a small expression language, a proved zlib, a proved ray
  tracer; a translation of "nearly all of Lean's Mathlib" into AnTT. Speed figures (zlib "about
  1.5x as fast as libdeflate") are marked preliminary by the README **[claim]**.
- **For agents:** two skill files (`skills/rattle`, `skills/antt`) with a work loop, a whole
  worked crate, a table of "Rust habits that fail", a table of "what to copy" for each kind of
  task, and the rule "Never get a pass by weakening a contract" **[doc]**.
- **Teaching (RattleLearn, third party):** about 214 lessons in 16 parts, cheat sheets ("Rust
  to Rattle", "Lean to AnTT"), a glossary, an index of 42 compiler errors. Each lesson has a
  level, a reading time, the commit it was checked against, recorded output, a one-question
  quiz, and exercises of the kinds "Predict" and "Break it" with hidden answers. Programs run
  locally under Bazel; no playground **[site]**.

## 3. Comparison

| Area | Rattle | Stitchwort | What differs |
|---|---|---|---|
| Purpose | Fast systems code (pointers, SIMD, threads), proved to the executable **[doc]** | A small total functional language; programs, tests and proofs in one language **[repo: README.md]** | Different kinds of language. |
| Where statements live | Contracts on functions, in AnTT; a program's function is re-written as a "twin" to be named in a contract **[doc]** | A `theorem` names the program's own functions **[repo: docs/guide/10-proofs.md]** | Ours has one language and no twins. Theirs ties the statement to the function it is about. |
| Finding the goals | Compiler-made goal record per function, facts named after the code, a crate-wide default tactic **[doc]** | Proofs follow the program by `cases`, induction that follows a function, the walk step; no default rule set, by decision **[repo: docs/proposals/cases-follows-the-program.md, simp-revisited.md]** | Same aim. Theirs is automatic and tied to loops and borrows we don't have. |
| Effects | Separate marks (`total`, `never_panics`, `unconfined`), IO as a log of system calls **[doc]** | Abilities in the arrow's row, handlers, proofs through handlers **[repo: docs/guide/08-abilities.md, 15-a-rule-about-every-request.md]** | We have the unified system their open questions ask for. |
| Memory | Ownership, borrowing, linear types, proved `unsafe` | Values; the runtime's business | Not our kind of problem. |
| Arithmetic | Overflow, bounds and NaN are proof duties | `Nat` is unbounded; `-` stops at zero, `/` is total **[repo: docs/syntax.md:2887-2888]** | Theirs can't say less than it reads here; ours can (idea 2). |
| What is trusted | Kernel, elaborator, cache, front end, machine model; listed with known holes **[doc]** | Kernel; cache; natives; backends tested, not proved **[repo: DESIGN.md §13]** | They prove the backend; we don't. Both trust a cache. |
| Saying what was trusted | Every check says how many items came from the cache unchecked; a second checker with no elaborator **[doc]** | `audit` lists axioms, open goals, empty hypotheses, what `main` touches; it reads the cache and doesn't say so **[repo: docs/syntax.md:3118-3185, crates/cli/src/main.rs:8099]** | The gap behind idea 1. |
| Testing the checker | Agent attacks; planted faults in the kernel **[claim]** | Soundness fuzzer with mutated statements, `cargo mutants` on the kernel, must-reject examples **[repo: docs/testing.md:290, :305]** | Level, except attacks on what statements mean (idea 2). |
| Feedback | Hours to build; seconds to minutes a check; Linux only | Seconds; a browser playground; a language server **[repo: README.md]** | Ours is much quicker. |
| Agents | Two skill files | `stitchwort agent-guide`, `explain`, the proving guide **[repo: docs/agent-guide.md]** | Level. |
| Packages, concurrency | No packages; threads, async, lock levels | No packages; concurrency undecided **[repo: docs/proposals/concurrency.md]** | Nothing to take yet. |

## 4. Ideas to borrow, best first

### 1. `audit` says what it took on trust

**The idea.** AnTT's check trusts its cache, and says so in every verdict: "What was taken on
trust is always said": how many items "were admitted on trust, or left unopened, rather than
checked", with a report field `"clean": false` while any were. Its advice: "For a verdict of
record, use an empty cache folder of its own ... or `--no-cache`"
([what "accepted" says](https://github.com/anthropics/rattle/blob/main/antt/docs/what-accepted-says.md)).
The reason is in Rattle's threat model: "over half of the false statements that it is known to
have accepted came through the cache" **[claim]**.

**Today.** `stitchwort audit` loads through the check cache like `check`
(`crates/cli/src/main.rs:8099`), and its output never mentions the cache
(`docs/syntax.md:3118-3185`). A cached entry is installed without type or termination checks
(`docs/core.md:635`). SW-2673 (a cache folder copied with a project is trusted; confirmed, marked
severe) is open, and offers as one fix "audit always checks in full", noting "A trust decision:
Matt's". I found no recorded answer. `check --recheck` and `check --verify-cache` exist; `audit`
is the command a proof lane and the merge gate rely on.

**What a user gains.** The one command whose job is "can I believe these theorems?" says what
its yes rests on, and has a form that rests on nothing on disk.

```
# A sketch: the last line doesn't exist, and the numbers are made up.
$ stitchwort audit Shop.Desk
  ✓ Shop.Desk.totalNeverNegative
  audited 14 theorems: 0 failed, 0 with warnings, 14 passed
  checked in this run: 212 declarations; taken from the check cache, not checked again: 1,804
  (`stitchwort audit --no-cache` checks every one)
```

**Cost.** Small: a count the session already has (`check` reports namespaces left unloaded),
one line of output, two fields in `--json`, the guide and `docs/syntax.md`. The larger choice
is whether `audit` should check in full by default. It would be slower on a warm project, by
about a full check.

**What could go wrong.** A line nobody reads. Lanes would keep using the cached form for speed,
so the merge gate or Overmind should run the full one.

**Recommendation: do.** Print the line always; keep the cache as the default for `audit`; have
the rolling check run `audit --no-cache`. That closes SW-2673's question without slowing lanes.

### 2. Attack what our statements mean

**The idea.** Rattle's makers set AI agents to write contracts that prove and say less than
they read. "They repeatedly found ways for a statement to say less than its source, and one let
a false `ensures` prove"; a later round "had over a thousand false claims" and found "several
more ways for source to mislead". The results are a list any author can read, "Contracts that
mislead", which begins: "A constant's or a parameter's name in a pattern binds a variable, so
`Some LIMIT` matches any `Some`"
([details](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL_DETAILS.md#contracts-that-mislead))
**[doc]**.

**Today.** We test that the checker refuses false theorems: the soundness fuzzer changes a
statement in one place and looks for a counterexample (`docs/testing.md:290`). `audit` warns of
hypotheses that can't all hold. The proving guide has a page on writing statements
(`docs/proving/statements.md`). Nobody has gone looking for statements that are true, check,
and promise less than a reader would think. Our known costly mistake is exactly this kind
(D3682: "a wrong or weakened statement, not a bad proof"). Planned and near: pinned statement
hashes (SW-5440), `audit --base` (SW-1029), mutants (SW-2056). Those catch a statement that
changed or a program no theorem pins down, not a statement that misreads from the start.

**What it would look like.** Our statements are in the program's language, so most of Rattle's
list doesn't apply. Some of it does. Two I'd expect to find:

```stitchwort
-- Sketches, not run. Each should check, and says less than it reads.

-- Reads "a discount never takes more than the price". `-` stops at zero on `Nat`,
-- so this holds of every discount, one larger than the price included.
theorem discountFits ∀ (price: Nat) (discount: Nat): price - discount ≤ price := arithmetic

-- Reads "the shares never come to more than the total". `/` is total (`a / 0 = 0`),
-- so it also holds when there is nobody to share with, and says nothing of that case.
theorem sharesFit ∀ (total: Nat) (people: Nat): (total / people) * people ≤ total := ?
```

Others to try, from Rattle's list: a name in a pattern that binds where a constant was meant;
a name that an import or a local quietly gives another meaning; a statement about a constant
that is later edited; "there exists" over a type whose rules the witness needn't keep; equality
on a type that hides part of its value (ours: abstract types, quotients).

**What a user gains.** A page in the proving guide, "statements that say less than they read",
with each trap and how to state it properly, and for each trap a verdict: refused, warned by
a lint or `audit`, or silent. The silent ones become lint or audit tickets.

**Cost.** One paper lane with probe files (Fable or Opus, by D3682's rule for "deciding what to
prove"). No compiler change in the lane itself.

**What could go wrong.** It finds little, because one language and no twins already removes
most of the ways. That would be worth knowing, and is cheap to learn.

**Recommendation: try small.** One lane, at most a day of agent time, output a guide page and a
list of findings.

### 3. One list of known holes, kept current

**The idea.** Rattle's threat model has a "Known holes" section that points to a running
record of every false verdict found, open or fixed, and tells the reader what to do meanwhile
(for a stale cache: "delete any old file and all checked files") **[doc]**.

**Today.** `DESIGN.md` §13 has "Known gaps", three rows; its cache row says "Trusted ...
`--no-cache` re-checks everything". The board has three backlog tickets labelled `soundness`
(SW-2673, SW-2684, SW-2686) that the table doesn't name. A reader of the design can't tell that one
gap is confirmed and marked severe.

**What a user gains.** One place that answers "what is known to be wrong with trust today, and
what should I do about it?".

**Cost.** An edit to one table, and a line in the workflow that a ticket labelled `soundness`
adds or removes a row. No code.

**Recommendation: do**, as an orchestrator's small job with idea 1. No decision needed unless
Matt wants the list somewhere more visible than `DESIGN.md`.

### 4. "Break it" exercises in the guide

**The idea.** RattleLearn ends a lesson with exercises of fixed kinds. "Break it" names an
edit that plants a bug ("Change `written` to `bytes.len()`") and asks what the prover will say;
the lesson's section is titled "The bug that can't hide" **[site]**. Rattle's own skill file
asks agents for the same: "Finish by planting bugs, and see each proof fail" **[doc]**.

**Today.** The guide's sixteen chapters have no exercises (searched `docs/guide`). Our agent
guide and proving guide already tell agents to "Break the program once and check the proofs
fail" (`docs/agent-guide.md:285`). The planned proving book has exercises (SW-2891's outline,
SW-2898). The playground could run a "break it" in the browser, which Rattle's readers can't.

**What a user gains.** The shortest demonstration of what a proof buys: change `≤` to `<`, and
watch the named theorem fail with a counterexample.

**Cost.** Writing, and a checked "broken" example per exercise so the quoted failure stays
true (the guide's examples are checked by a test).

**Recommendation: later.** Fold into the proving book when it is written; not a job of its own.

## 5. Looked at and left

- **Contracts on the function (`requires`, `ensures`).** Ours are theorems beside the program,
  and preconditions are proof arguments or proof fields. A second way to say the same thing,
  for a language with no loops or borrows to generate goals from.
- **Compiler-made goal lists and facts named after the code.** Near what `cases`, induction
  that follows a function and the walk step do. Our measured savings from that line came in
  well under the sketches, so no new push from this evidence.
- **A crate-wide default tactic with its own lemma list.** Decided against: "named rule sets,
  no default set" (`docs/proposals/simp-revisited.md`, kept by `closer.md`). Rattle uses one
  and its skill file still tells agents to "expect twenty runs or more"; no evidence to reopen.
- **`specs/` and `proofs/` as folders, with a rule that specs never name proofs.** The aim, a
  small surface to review, is SW-5440 (`stitchwort spec`, pinned statement hashes). One detail
  worth adding to that ticket: `antt-core --show NAME` prints a statement "after all that the
  statement mentions", the full reading list for one theorem.
- **A second checker with no elaborator (`antt-core`).** Our kernel already re-checks every
  term the elaborator makes, and `check --recheck` sends cache entries through it again
  (`docs/core.md:11`, `:633`). A separate binary would add independence from the loader only.
- **Proving the backend down to machine code.** The step we don't have (`DESIGN.md` "Known
  gaps": "Extractor and encoders/decoders: Trusted, not verified"). It is the bulk of Rattle,
  with a processor model. Out of scale for us; `docs/proposals/backend-trust.md` is our line.
- **Planted faults in the kernel.** AnTT reports its tests "caught 4,710 of 7,081 faults
  planted in it". We have `cargo mutants` on the kernel (`docs/testing.md:305`, `:350`).
- **Operators as proof duties, and the Rust dialect.** `Nat` doesn't overflow, and subtraction
  and division are decided (`docs/proposals/subtraction.md`, `total-division.md`). Idea 2
  looks at what those decisions cost in statements.
- **Linear types, pinning, SIMD, inline assembly.** A systems language's needs.
- **Lock levels for deadlock freedom.** A note for `docs/proposals/concurrency.md` when it is
  taken up: a lock type with a numeric level, and a proof that locks are taken from the highest
  down. No work now.
- **`x.old` and `x.new`, type models, ghost fields.** For mutable references. Our values are
  their own models; ghost fields are already proposed (`erase-proof-data.md`, SW-2042).
- **Trait laws that must be proved; named instances.** We have laws on interfaces and named
  instance arguments.
- **A Mathlib translation.** A large tool for a different type theory. Our std grows by lanes.
- **The skill file's form.** Its "what to copy" table (task, then the example to start from)
  is a good shape for our agent guide; an editing matter. Its hard rule against weakening a
  contract is our D3688.
- **Cheat sheets for people coming from another language.** We have `docs/compared.md`.
- **Bazel, no packages.** Nothing to learn.

## 6. What we do that they don't, where it points

Three of Rattle's ten open questions describe things Stitchwort has. "Can we unify these with
an effect system in the surface language?": abilities. "How can we make contracts legible to
human readers that aren't familiar with AnTT?": our statements are written with the program's
own functions, with no twins. "Toolchain and package management": ours installs in seconds and
runs in a browser. Rattle also makes "no claims about time, memory usage"; we have cost bounds
(`docs/proving/cost-bounds.md`).

Where Rattle is ahead is depth, not ideas we lack: its proofs reach the executable, and it
proves code we would never write.

The useful thing is its record of failure. With a kernel in place, its false verdicts came
from two places: the cache, and text that meant something other than it read. Both apply to
us. We trust a cache without saying so in the verdict, and we have never attacked our own
statements. That is where this comparison points: not new language, but saying plainly what a
"passed" rests on, and checking that a statement says what it seems to.

## 7. Questions for Matt

1. **Should `audit` say how much of its verdict came from the cache unchecked, with the
   rolling check running it with no cache (idea 1)?** This also answers SW-2673's open trust
   question. Recommendation: yes; keep the cache as `audit`'s default so lanes stay fast.
2. **One lane to attack what our statements mean (idea 2)?** A paper lane with probe files;
   output a guide page of traps and tickets for the silent ones. Recommendation: yes, one lane.

Ideas 3 and 4 need no answer: one is a small edit, the other waits for the proving book.

## What I couldn't verify

- Everything Rattle claims about itself that needs a run: that the examples verify, every speed
  figure, the build times. I ran nothing; the compiler alone takes hours and needs Linux.
- The counts in its account of testing (faults planted, attacks, "over half ... through the
  cache"). They are its makers' reports about their own tool, some relayed from AnTT's notes.
- AnTT's soundness record and ledger, which I only sampled (about 200 KB of dense notes), and
  the separation-logic guide for hand proofs, which I didn't read.
- Who at Anthropic wrote it, and any official announcement. The repository names no authors,
  and one search of anthropic.com found none. News sites give 17 or 18 December; GitHub's
  creation date is 17 December.
- The public reception. A search summary called it "largely negative"; the one article I
  tried to open refused the fetch. The issue tracker is mostly noise.
- RattleLearn beyond four pages (home, about, errors, first lesson), read through a
  summarising fetch, not as raw text. Its lesson count is that fetch's count of links. It
  doesn't say who runs it or whether AI wrote it.
- Whether Rattle has editor support for `.rt` files: I saw none in `rattle/`, and didn't
  search every folder.
- Our side: that the two sketched theorems in idea 2 check as written (not run), how many
  declarations a warm `audit` skips (the numbers in idea 1's sketch are invented), and whether
  SW-2673's decision was answered somewhere I didn't search (board, proposals and reviews had
  nothing under its D number).
