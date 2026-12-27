# Blood (blood-lang.org): what it is, and what to borrow

**Status:** research note, paper lane SW-8905, 27 December 2026. Matt asked: "Run a Fable
research lane on Blood and its ecosystem, comparing any ideas we might borrow for Stitchwort".
Nothing was built or run.

**Sources.** The site ([blood-lang.org](https://blood-lang.org/), its
[llms.txt](https://blood-lang.org/llms.txt), changelog and example files) and the repository
[anomalyco/blood](https://github.com/anomalyco/blood), read from a shallow clone of branch `dev`
at commit `c554e7de` (27 Dec 2026, 22:12 UTC), plus GitHub's API for dates and counts. Nothing of
Blood's was installed or run. Marks: **[doc]** Blood's own documentation says so; **[code]** the
file is in the repository and I read it; **[claim]** the site or README says so and I found
nothing that checks it; **[repo]** our own code or docs, by path. Blood links are to the `dev`
branch and will move: it has no backward compatibility yet.

## 1. In ten lines

1. Blood is a general-purpose language that compiles to native code and WebAssembly: Rust-like
   syntax, memory safety without a garbage collector, and no lifetime annotations **[doc]**.
2. It is made by Anomaly ([anoma.ly](https://anoma.ly)), the GitHub organisation that also
   publishes OpenCode. Of the ten largest contributors, one has two thirds of the commits (GitHub API).
3. It is very new and very large. The public repository dates from 12 December 2026, the first
   release there is v0.0.19 (22 Dec) and the latest v0.0.25 (27 Dec). It calls itself "early
   pre-alpha", with known gaps in its ownership checker and unaudited cryptography
   ([SECURITY.md](https://github.com/anomalyco/blood/blob/dev/.github/SECURITY.md)).
4. Already there: a self-hosting compiler, about 90 first-party packages (UI, SQL, HTTP, TLS,
   compression), two dozen command-line tools, a language server, four editors, 16,000 stars.
5. Its aim is a different one from ours: speed, systems programming and a fast edit-to-verdict
   loop. It has no proofs. Its own rules say so: contracts "are checked while the program runs.
   They are not proofs."
6. Its effect system is simpler than ours: a function lists the services it `needs` and the
   errors it `fails` with, and a test swaps a service for a fake. We already have all of that,
   and handlers that can do more.
7. It is built for AI agents to write, openly: a skill file, an `AGENTS.md`, an `llms.txt`, an
   install prompt to paste into an agent. We have the equivalents already.
8. **Is there something to borrow? Yes, a little, and mostly in testing.** Three ideas are worth
   work: a model-checking library (ours could end in a theorem, theirs can't); property tests
   that record their random draws, so a failure shrinks and replays; and wiring several handlers
   in one flat line.
9. Three more are worth a look later: rewrite rules as data, a size budget for agent
   instruction files, and seed-swept schedules for concurrency tests.
10. The rest (ownership, compile-time code generation, the incremental store, capability lists
    for packages) is either against a decision of Matt's, about performance, or not yet relevant.

## 2. Blood in brief

### Main ideas

**Services and failures in the signature.** A function says which services it uses and which
errors it can raise. A root (`main` or a test) supplies implementations, called layers, with
`provide`. Service calls are resolved at compile time; there are no resumable handlers
([effects guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/effects.md),
[README](https://github.com/anomalyco/blood#replace-a-service-in-a-test)) **[doc]**:

```rust
fn page_size() -> u64 needs { std.sys.Fs } {
    let text = std.sys.Fs.read_text("page_size.txt") ?? ""
    std.num.parse_u64(text.trim()) ?? 25
}

test "read the page size from a file" {
    provide { std.sys.MemFs } {
        std.sys.write_text("page_size.txt", "50\n")?
        assert page_size() == 50
    }
}
```

One `provide` takes several layers, sorts out which depends on which, and stacks wrappers
(logging, sign-in) over a base. Errors are typed: `fails { TooBig }`, `fail`, `?` to pass one
up, `??` for a default, and `try … catch` that must cover every failure.

**Ownership without lifetimes.** Parameters are read borrows unless marked `mut` or `move`; the
checker works out where each borrowed view came from. No hidden reference counts
([ownership guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/ownership.md))
**[doc]**. The security page says the checker "still accepts some unsafe programs".

**Property tests on a recorded tape.** A test that takes a `std.Tape` draws its input from it.
Every random choice is recorded, so a failing run replays exactly, and is shrunk by lowering
and deleting recorded choices, with no shrinker written per type
([std/tape.blood](https://github.com/anomalyco/blood/blob/dev/std/tape.blood) **[code]**,
[testing guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/testing.md)):

```rust
test "all rows fit on the pages" (seed: u64, mut random: std.Tape) {
    let rows = random.pick(1000)
    assert page_count(rows) * 25 >= rows
}
```

The README says this shrinks from 535 rows to 1 and prints a `--replay` token **[claim]**.

**Model checking as a library.** `pkg/verify` takes a model (start states, actions, a step
function, a check) and visits every reachable state. A violation comes with the shortest trace.
The verdict is a value: `Proved`, `Bounded` (stopped early, "never a proof"), `Sampled`,
`Violated`, `Unknown` ([verify README](https://github.com/anomalyco/blood/blob/dev/pkg/verify/README.md),
[airlock example](https://blood-lang.org/airlock.blood.txt)) **[doc]**:

```rust
test "both doors must never be open together" {
    let lock = Airlock { interlock: true }
    let model = verify.spec<Airlock, State, Action>(lock)
    let report = model.try_explore(.{ name: "airlock" })
    assert report.verdict is verify.Proof.Proved { .. }
}
```

"Proved" here means "every state of this finite model was visited by this program", not a
checked proof. The same library has liveness, conformance of an implementation to a model,
linearizability, and `verify.breaks(mutant, …).assert_caught()`: a broken version that some
check must catch.

**Refined types and contracts, checked at run time.** `type Month = u8 where self >= 1 && self
<= 12` rejects a bad literal at compile time and traps otherwise; `Month.check(n)` gives an
`Option` ([refinements example](https://blood-lang.org/refinements.blood.txt)). `requires` and
`ensures` are run-time checks.

**Code generation at compile time.** `@derive(std.Json)`, `@derive(http.Api)`,
`@derive(sql.Row)` call Blood functions that produce code
([JSON example](https://blood-lang.org/derive-json.blood.txt),
[style.md](https://github.com/anomalyco/blood/blob/dev/docs/style.md): "`@derive` is the sole
AST extension point (no inline macros)").

**Structured concurrency, testable.** `scope`, `fork`, `all`, `race`, `with_timeout`; under the
test interpreter, tasks run on a deterministic scheduler with virtual time, so a test with
sleeps takes no time and gives the same answer each run
([concurrency guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/concurrency.md))
**[doc]**.

**A store behind the compiler.** Check results live in a store outside the project. A body-only
edit doesn't recheck callers, and `blood test FILE` runs only the tests that reach what changed
([compiler workflow](https://github.com/anomalyco/blood/blob/dev/docs/compiler-workflow.md)).
The README's "0.2 seconds for a one-line change in 3.6 million lines" is a **[claim]**.

### Ecosystem

- **Tools:** one `blood` command: `check`, `test`, `lint --fix`, `build`, `bench`, `profile`,
  `map --sig` (signatures by glob), `show --callers`, `guide TOPIC` (docs from the binary),
  `rewrite` (migrations), `pkg`, `lsp`
  ([SKILL.md](https://github.com/anomalyco/blood/blob/dev/skills/blood/SKILL.md)).
- **Editors:** VS Code, Zed, Neovim, Sublime Text; tree-sitter and TextMate grammars
  ([editors](https://github.com/anomalyco/blood/blob/dev/editors/README.md)).
- **Packages:** no registry. A package is a Git repository and a tag; `package.lock` pins
  contents. A manifest lists the host access (`caps`) each dependency may have, and the compiler
  refuses a downloaded package that needs more
  ([packages guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/packages.md)).
- **Libraries:** about 90 under [`pkg/`](https://github.com/anomalyco/blood/tree/dev/pkg), in
  the same repository: native UI, SQL with a SQLite written in Blood, Postgres, HTTP, gRPC, TLS,
  regex, image and audio codecs.
- **Programs:** 24 tools under [`apps/`](https://github.com/anomalyco/blood/tree/dev/apps)
  (`bgrep`, `bjq`, `bsed`…), and in the same organisation
  [bloodshot](https://github.com/anomalyco/bloodshot) ("a code-first film studio", 4,456
  stars), [blood-web](https://github.com/anomalyco/blood-web) (a web framework),
  [blood-benchmarks](https://github.com/anomalyco/blood-benchmarks), blood-watch, a Discord bot.
- **For agents:** `skills/blood/SKILL.md` with a "write this, not that" table and a generated
  list of library signatures kept in step by a test; `AGENTS.md` capped at 8 KiB; an optional
  local log of every command with the agent's session ID; a rule to test diagnostic and syntax
  changes "on agent evals" ([AGENTS.md](https://github.com/anomalyco/blood/blob/dev/AGENTS.md)).
- **Community:** issues only ("We're not taking outside pull requests"), a Discord, 3,021 open
  issues and pull requests.
- **What it builds on:** its documents cite no papers and name no influences. I searched the
  docs for the usual names and found none, so I don't name any.
- **A name clash:** a web search also turns up a different, unrelated research language called
  Blood (`jkindrix/blood`). I didn't look at it.

## 3. Comparison

| Area | Blood | Stitchwort | What differs |
|---|---|---|---|
| Effects | `needs { S }` on a function; layers supplied by `provide` at a root; resolved at compile time **[doc]** | Abilities in the arrow's row, handlers as ordinary functions (`Clock.fixed`, `Files.simulate`, `Net.scripted`), laws and proofs about effectful code **[repo: docs/guide/08-abilities.md]** | Ours are more general (a handler can resume, collect, run a state). Theirs wire up more tidily: one flat `provide`, dependencies sorted. |
| Errors | `fails { E }` beside `needs`; `?`, `??`, exhaustive `catch` | `Fail`, `Throw E` in the row, `Result`, `let p <- e` **[repo: docs/syntax.md "`Fail` and `Result`"]** | Same idea. Nothing to take. |
| Memory | Ownership and borrowing, inferred; linear types; no collector | Values; the runtime's business | Different kind of language. Performance work is closed here. |
| Types and proofs | Refined types and contracts checked at run time; a certificate checker inside the compiler for bounds; no theorems | Dependent types, a kernel, theorems, proof fields on records **[repo: docs/core.md, docs/guide/03-data.md:192]** | We prove; they test and explore. |
| Testing | Seeded and tape tests with shrinking and replay tokens; model checking; fuzzing; mutation gates | `test`, counterexample search over theorem statements, smallest input first; "There are no property tests yet" **[repo: docs/guide/09-testing.md:181]** | Theirs is richer. This is where the borrowing is. |
| Re-checking | A store of results; body edits don't recheck callers; tests chosen by reach | A check cache, a per-test cache key, content hashes that ignore names and layout **[repo: docs/proposals/test-cache-key.md, check-cache.md]** | Comparable in design; theirs claims more speed. |
| Packages | Git tags, a lock file, capability lists per dependency | Projects of several files; no third-party packages **[repo: docs/proposals/multi-file.md]** | Not a question for us yet. |
| Code generation | `@derive` runs Blood functions at compile time | Marks such as `@[json]`, written from a description of the type **[repo: docs/syntax.md:883]** | Matt decided against macros. |
| Tools | check, lint with fixes, rewrite, profile, bench, language server, four editors | check, lint with fixes, rename, doc, uses, search, audit, goal, language server, VS Code, playground | Theirs has rewrite rules as data; ours has proof tools. |
| Agents | Skill file, `AGENTS.md`, `llms.txt`, command log, size budgets on docs | `stitchwort agent-guide`, `explain CODE`, proving guide **[repo: docs/agent-guide.md]** | Level. They budget their instruction files; we don't. |
| Maturity | Two weeks public, pre-alpha, huge | Private, small, checked by a kernel | |

## 4. Ideas to borrow, best first

### 1. A model library whose verdict is a theorem

**The idea.** Describe a small machine: its start states, its moves, one step. Ask whether a
bad state can be reached. If so, get the shortest run of moves that reaches it. Blood's
`pkg/verify` does this and stops at "I visited every state".

**Today.** We have the parts and not the thing. `Graph.reachable` gives the set of reachable
vertices, and `Graph.reachableIff` proves the set is exactly the reachable ones
(`crates/elab/src/std/Graph/Search.sw:2341` and `:2359`); `Graph.breadthFirst` counts the
steps. There are `Finite` and `Decidable` in std. No guide page or proposal mentions model
checking (searched `docs/guide`, `docs/proposals`, the board).

**What a user gains.** For a sign-in flow, an order's life, a door interlock: a test that shows
the shortest way to break the rule, and then, from the same model, a theorem that no reachable
state breaks it. Blood can't give the second.

```stitchwort
-- A sketch: `Model`, `firstBreak` and `safeEverywhere` don't exist.
type Door = | Shut | Cleared | Open
type Airlock = { inner: Door, outer: Door }
type Move = | Inner | Outer

def airlock: Model Airlock Move :=
  { start = [{ inner = Shut, outer = Shut }], moves = [Inner, Outer], step = Airlock.step }

def Airlock.safe (lock: Airlock): Bool := not (lock.inner == Open && lock.outer == Open)

-- Fails with the shortest run of moves to a bad state.
test "the doors are never both open" := airlock.firstBreak Airlock.safe == None

theorem airlockSafe ∀ (lock: Airlock) (reached: airlock.Reachable lock): Airlock.safe lock :=
  Model.safeEverywhere airlock Airlock.safe byComputing
```

**Cost.** A std namespace over `Graph`: a record, a search that keeps the path, and one lemma
from `reachableIff`. No compiler or kernel change. A guide section. The unknown is size: how
many states a proof by computing can visit before the kernel's allowance runs out.

**How sure.** Fairly sure it's useful and on our line (services with state are the current
direction). Unsure of the size limit.

**Recommendation: take, as a pilot.** One probe file by hand first: the airlock, and one model
of a few thousand states to find the limit.

### 2. Property tests that record their draws

**The idea.** A property test draws its input through a recorded stream of choices. A failure
is shrunk by editing the record, so any generator shrinks for free, and the record is a token
to paste into a regression test. Fakes that fail at random draw from the same record, so a
failing run of a service replays exactly.

**Today.** No property tests (`docs/guide/09-testing.md:181`). They're decided (D1155: "`test`
with parameters") and planned as stage 4 of `docs/proposals/counterexample-search.md` (line
561), with an `Enumerate`-style interface for custom generators. The search already tries
small inputs first, so built-in types need no shrinking. Random draws are functions in the
`{State Nat}` row (`docs/syntax.md` "`Random`").

**What a user gains.** A generator is an ordinary function that draws, with no interface to
implement; a failure is small and repeatable; a failure found once becomes a one-line test.

```stitchwort
-- A sketch: parameters on `test`, `from` and `Test.replay` don't exist.
def anyOrder (): {State Nat} Order :=
  { quantity = Random.drawBetween 1 20, express = Random.drawChance 4 }

test "postage never exceeds the total" (order from anyOrder) := order.postage ≤ order.total
--   ✗ postage never exceeds the total
--       order = { quantity = 1, express = True }      replay: sw1_3k9f

test "postage: one express item" := Test.replay "sw1_3k9f" anyOrder (order => order.postage ≤ order.total)
```

**Cost.** It changes stage 4's design, not its size (estimated there at about 4 lane-days): a
handler for the draws that records and replays, a shrink loop over the record, the token. It
might replace the planned generator interface, which would be a saving.

**How sure.** Sure the technique works: it's Blood's whole test stack **[code]**. Less sure
how often we'd need custom generators, since enumeration covers plain data.

**Recommendation: look closer.** When stage 4 is scheduled, write its design with the recorded
stream as the first option. Not before.

### 3. Several handlers in one flat line

**The idea.** Blood's `provide { A, B, C } { body }` installs three layers without nesting.

**Today.** Each handler takes a function, so a service's `main` nests:
`Net.real (() => Stock.overNet (() => Http.serveWith respond))`
(`docs/guide/examples/calling-service.sw:115`); `desk.sw:121` nests `Env.real`,
`Files.onDisk` and `State.eval` three deep, with the closing brackets piling up. I found no
proposal for a flat form.

**What a user gains.** A `main` and a test that read top to bottom. The gain grows with each
ability a service adds (clock, files, net, database, log).

```stitchwort
-- A sketch: this use of `with` doesn't exist.
def main(): {IO, Fail, Partial} () :=
  with Env.real, Files.onDisk
  let settings := Settings.read ()
  let desk := Desk.load settings.file
  with State.eval desk
  Http.serveWith (port := settings.port) (respond settings)
```

**Cost.** User-visible syntax, so Matt's: the parser, both formatters (the self-hosted one
would refuse it until a slice takes it), the guide, `docs/syntax.md`. It is sugar for the
nesting, so nothing in the kernel. I would not take Blood's sorting of layers by dependency or
its default layers: that is the framework doing too much, and D4166 keeps `main` plain.

**How sure.** Middling. The pile-up is real in the guide's own examples; whether it hurts in
practice I can't tell from five files.

**Recommendation: look closer.** A short proposal, starting from a count of nesting depth in
the service examples and `aoc/`.

### 4. Rewrite rules as data

**The idea.** `blood rewrite RULES.blood` applies a file of rules across a code base: renames,
and typed patterns such as `cache.old($x)` to `cache.new($x)`. Each release ships its rules, so
upgrading is a command
([upgrading guide](https://github.com/anomalyco/blood/blob/dev/docs/guide/upgrading.md)).

**Today.** `stitchwort rename`, `lint --fix` and `check --fix` (`docs/syntax.md:235`, `:972`).
A new sweep that isn't a rename needs a lint written in Rust, or a lane editing by hand.
`docs/proposals/refactoring.md` covers rename and editor actions, not patterns.

**What a user gains.** A sweep such as "`Set.fromList xs` becomes `xs.toSet`" is one line, and
we can do what Blood can't: accept an edit only if the declaration's content hash is unchanged,
or a named lemma proves the two sides equal.

```
# A sketch: the command doesn't exist.
stitchwort rewrite 'Set.fromList $xs' '$xs.toSet' --by Set.fromListToSet
```

**Cost.** A pattern matcher over the syntax tree, reusing rename's trial check. Medium. We
have no users to migrate, so the gain is only our own sweeps.

**How sure.** Unsure it pays: I didn't count how many past sweeps were pattern-shaped.

**Recommendation: look closer**, cheaply: count the sweep tickets of the last month that a
pattern rule would have done.

### 5. A size budget for agent instruction files

**The idea.** Blood caps its agent documents by a checked table
([docs-budget.tsv](https://github.com/anomalyco/blood/blob/dev/tools/docs-budget.tsv):
`AGENTS.md` 8,192 bytes), with the rule "Out of room? Cut something, or link to the code", and
tells agents to ask the tool for live facts instead of copying lists into prose.

**Today.** `CLAUDE.md` is 30,747 bytes and `docs/workflow.md` 75,741 (`wc -c`, this branch).
Every lane reads the first; the weekly agent-feedback review proposes additions.

**What we'd gain.** Less for each lane to read, and pressure to move history and quotations out
of the rules.

**Cost.** A test with a table of caps, and one editing pass. Process, so Matt's.

**How sure.** Sure it's cheap. Unsure of the benefit: our files are long partly because they
record why.

**Recommendation: look closer**, as an item for the next weekly agent-feedback review.

### 6. Seed-swept schedules for concurrency tests

**The idea.** Under Blood's test interpreter, tasks run on a deterministic scheduler with
virtual time; `--seeds 0:64` tries 64 schedules, and a failing one prints a token that replays
it.

**Today.** Concurrency isn't decided. `docs/proposals/concurrency.md` already has a scheduler
driven by a written schedule (`concurrency/interleaving.sw`) and sketches `Task.simulate`.

**What a user gains.** Beyond the written schedule: many schedules tried from seeds, and, with
idea 1, every schedule of a small model explored.

**Cost.** Nothing now. A paragraph in the concurrency design when it's taken up.

**How sure.** Sure it fits; it is the design we already lean towards.

**Recommendation: look closer**, when concurrency is decided. No work before.

## 5. Looked at and left

- **Ownership, borrowing, linear types.** A systems language's answer to memory. Performance
  work is closed, and `docs/proposals/consume-once.md` and `borrow-inference.md` already cover
  our side.
- **`@derive` running functions at compile time.** Against "no macros, descriptions of types
  instead".
- **Refined types checked at run time.** Our proof fields do it at compile time
  (`docs/guide/03-data.md:192`). The one thing they generate and we write by hand is the checked
  constructor (`Month.check`, our `Room.of`); small, and only worth it if it keeps coming up.
- **Run-time `requires` and `ensures`.** We prove them.
- **Mutation gates by hand (`verify.breaks`).** Already sayable as a theorem that a broken
  version fails the spec. The automatic kind is our SW-2056 (`audit --mutants`), still in the
  backlog.
- **The store and incremental checking.** Same design as our check cache and test-cache key;
  closing the speed gap is performance work.
- **Tests chosen by reach.** Our per-test cache key does the same job.
- **Capability lists for dependencies.** We have no third-party packages. When we do, a
  function's row already says what it can touch, which is the stronger form: Blood's own guide
  notes that `caps` "doesn't limit caller-passed access".
- **Default layers for `main`, layers sorted by dependency.** The framework doing too much.
- **No imports, every name fully qualified.** Ours are decided.
- **The agent kit (skill file, `llms.txt`, docs from the binary).** We have `agent-guide` and
  `explain` (SW-5441 done). Their "write this, not that" table is a good form for the syntax
  crib; an editing matter.
- **The command log with the agent's session ID.** Would give data on where agents struggle;
  "measure the repair loop" in `docs/research/agent-languages.md` (idea 5) already proposes it.
- **Verdict words (`Proved`, `Bounded`, `Sampled`).** We already keep theorem, test and "weak
  evidence" apart.
- **Batteries in one repository (UI, TLS, codecs).** A matter of scale, not an idea.

## 6. What we do that they don't, where it points

Blood's ladder of confidence has three rungs: a test, a property test, an exhaustive walk of a
finite model. Its documents are careful that none is a proof. Ours has the top rung, a theorem,
and is thin in the middle: no property tests, no model walk. Ideas 1 and 2 fill the middle, and
both can connect to the top in a way Blood's can't: a walk that ends in a theorem, and a
counterexample search that already shares its generators with proofs. That is the direction
this comparison points: not more proof power, but more cheap rungs below a proof, each leading
up to one.

## 7. Questions for Matt

1. **Pilot the model library (idea 1)?** One probe file: the airlock with its test and theorem,
   and a model of a few thousand states to find where proof by computing stops. Recommendation:
   yes, one small lane; a proposal only if the pilot works.
2. **A short proposal for flat handler wiring (idea 3)?** It is user-visible syntax.
   Recommendation: yes, as a paper lane when a slot is idle; not urgent.

Ideas 2 and 6 need no answer now: each is a note for a design already waiting its turn.

## What I couldn't verify

- Every speed figure (the comparisons with ripgrep, jq, simdjson and others; 0.2 s re-checks;
  the WebAssembly sizes). All are Blood's own; the benchmarks repository exists and I didn't
  run it.
- That the examples run. The site says they run on 0.0.19; I ran nothing.
- "3.6 million lines". I counted 6,075 `.blood` files under `compiler`, `std`, `pkg` and
  `apps`, not lines.
- How sound the ownership checker is. Blood says it has gaps.
- How the code was written. The pace (4,973 commits on `dev`, a first public release two weeks
  ago) and the agent rules suggest agents wrote much of it; no document says so.
- Who Anomaly is beyond the GitHub organisation and its site, and what was developed before
  the repository's creation date.
- What is said on the Discord, and the third-party write-ups a search found
  ([one](https://flaviocopes.com/blood/),
  [another](https://essamamdani.com/blog/blood-programming-language-deep-dive-2026)), which I
  didn't read in full.
- Our side: whether the kernel can check a model of useful size by computing (idea 1), and how
  many past sweeps were pattern-shaped (idea 4).
