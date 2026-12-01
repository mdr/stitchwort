# Languages for AI agents: agentlanguages.dev, where Stitchwort fits, what to take

**Status:** research note, paper lane SW-5438, 1 December 2026. Matt asked: "have a dig
through https://agentlanguages.dev/ and the languages referenced ... can we steal any good
ideas? Where do we fit into this framework?" Nothing was built.

**Sources.** The catalogue was read in full from its machine-readable text,
[llms-full.txt](https://agentlanguages.dev/llms-full.txt) (432 KB, 52 entries, "as of 30 Nov
2026"), and the home page's camps and methodology sections. Each entry's own repo, site or
paper was then visited on 1 December 2026, mostly the README through the GitHub API plus the
star count, last push and latest release; some project sites weren't fetched separately where
the repo README covered them (M9, Muro, SEMAPRAX, Vera, Vow, Zero, Kujo, Lumen, reqlan, Plasm,
Koru). Two subagents did most of the per-language visits; I re-read the Zero, Lom, Sigil and
Thermite sources myself for the ideas ranked below. Marks: **[own]** from the project's own
materials; **[site]** from agentlanguages.dev only, not confirmed in the project's own
materials; **[repo]** our own code or docs, cited by path.

**Links that failed or misled** (1 Dec 2026): codong.org has an expired TLS certificate (the
repo is fine); the B-IR article redirects to a GitHub blob, and its repo (`imjasonh/loom`) has no
README; raskell.io, listed for BHC/hx, is a personal blog; Plumbing's listed arXiv paper
(2602.13275) is a different paper by the same author ("Artificial Organisations"), and I found
no repo for Plumbing; MoonBit's paper PDF link 404s (the abstract is on
[researchr](https://conf.researchr.org/details/icse-2024/llm4code-2024-papers/9/MoonBit-Explore-the-Design-of-an-AI-Friendly-Programming-Language));
`prove.botwork.se` redirects to prove-lang.org; Codex's repo is now `damiant3/Cobblestone`,
Jacquard's is now `FriendMachine/jacquard-lang`, and X07's repo is archived.

## 1. The framework, and where Stitchwort sits

The site admits a language when "its designers explicitly target LLMs or agents as authors";
tools that call an LLM at run time are out. It sorts them into three camps by what they think
the problem is ([home page, #camps](https://agentlanguages.dev/#camps)):

| Camp | The problem, in the site's words | Answer | Entries (primary camp) |
|---|---|---|---|
| Syntactic | "models trip on syntax" | a surface where "every token has one job": fewer constructs, prefix forms, keywords for operators, JSON ASTs | 17 |
| Verification | "The model doesn't need to be right. It needs to be checkable." | mandatory contracts, refinement types, effect systems, SMT or proof checks | 23 |
| Orchestration | "It isn't a language problem. It's an agent-coordination problem." | sequencing, sandboxes, audit trails, approval gates at run time | 8 |
| Adjacent / unclassified | | | 1 + 3 |

Entries can span two camps. Maturity is a label, not a scale: "working compiler", "early
implementation", "research paper", "thought experiment". Classification is self-submitted and
reviewed by the maintainer (Alasdair Allan, who also wrote Vera), and the catalogue is
"descriptive, not promotional. No ranking."

**Where Stitchwort sits.** Matt's guess is right: **verification**, and at its far end. The
camp's typical checker is runtime contracts, an SMT solver (Vera, Intent, Thermite) or a bounded
model checker (Vow); only Muro and Codex have dependent types with proofs written in the
language, as we do. Evidence: a kernel that re-checks every term the elaborator produces
(`docs/core.md`, opening table), totality as a guarantee (DESIGN.md §1, §5), theorems as
ordinary declarations, `stitchwort audit` for axioms, open goals and vacuous hypotheses
(`docs/syntax.md`, "Auditing theorems"), and a proving guide written for AI agents
(`docs/proving-guide.md`: "This page is for an AI agent proving theorems in Stitchwort").

We touch the other two camps a little, not enough to claim them:

- **Syntactic, weakly.** We have the camp's "one canonical way" in spirit: a formatter, lints
  that push one spelling (`L-MATCH-SOME`, `L-RECEIVER-FIRST`, `docs/syntax.md` "Lints"), and
  content hashes that ignore layout. But our syntax is designed for people reading it (D2363,
  D2367), and nothing in it is shaped by token counts.
- **Orchestration, not really.** Abilities are an effect system in types, and `main`'s row
  (`{IO, Files, Fail, Partial}`) is a static manifest of what a program may do
  (`docs/syntax.md`, "`IO`"), which is the substrate Jacquard and AILANG build their run-time
  grants on. We have no workflow, approval or audit-trail features, and don't want them.

**By the site's own bar we might not be admitted.** It requires the designers to target agents
as authors explicitly. Our README says "a small, total, dependently-typed functional language,
for fun and exploring ideas", and DESIGN.md's goals don't mention agents. In practice most of
our code and proofs are written by agents, and the agent tooling (below) is deliberate. If we
want the listing, the README and the web page would need to say so (section 5).

## 2. The languages

Camp is the site's (primary, then secondary). "Far along" is from the project's own repo on
1 Dec 2026: stars, last push, release. "For us" is the one thing most relevant to Stitchwort,
or "nothing".

| Language | Camp | Core idea | Far along | For us |
|---|---|---|---|---|
| Axis | Syn, Ver | 12-construct backend DSL for 1B-7B models, LL(1) | 3 stars, no release | grammar exported as a state machine for constrained decoding |
| B-IR / Loom | Syn | blog post: unicode opcodes, then a pipe DSL with `@should` contracts | design spec, 0 stars | nothing |
| Canlang | Syn, Ver | CRUD business-app DSL; `examples` blocks attached to each operation | v0.1.3, 0 stars | examples live beside what they test (we have this: `stitchwort doc` shows them) |
| Codong | Syn | one function per task; JSON errors with `fix` and `retry` | v0.1.3, 75 stars | `retry: bool` on a diagnostic |
| Faber Romanus | Syn | glyph syntax, keywords "chosen by a council of models", locale packs | experimental, 2 stars | nothing |
| ilo | Syn, Ver | token-minimal; scripted agent sessions' failures filed as language bugs | 13 stars, active | the measurement loop (idea 5) |
| Laze | Syn | weekend experiment: a language an LLM designed | 4 stars | nothing |
| LLMLang | Syn, Ver | prefix-arity AST, De Bruijn indices, affine types | v0.5, "largely vibecoded" | nothing |
| Lume | Syn | backend language to Go; `lume kb pack --max-tokens N` | 7 commits, one day | token-budgeted context pack (idea 6) |
| Magpie | Syn | SSA as the surface syntax | 63 stars, no release | it accepts 2.3x tokens for fewer retries [site] |
| Mog | Syn, Ver | embedded, no operator precedence, host-granted capabilities | 148 stars | a spec that fits in 3,200 tokens |
| NERD | Syn | operators as English words | 171 stars, "early days" | nothing |
| Separan | Syn, Ver | named block closers; edit scopes checked in CI | 2 stars | edit scopes (we have a semantic version: `trial-edits --proofs-only`) |
| Sever | Syn | single-character opcodes; author disclaims it as art | thought experiment | nothing |
| Tacit | Syn, Ver | AST is the source; BLAKE3-addressed definitions; typed holes for bad code | v0.7.10, 7 stars | same bet as ours on hashes and error nodes |
| With | Syn, Ver | self-hosted systems language with ownership; numbered design rulings | v0.16, 48 stars | nothing agent-specific in its README |
| X07 | Syn | programs are JSON ASTs edited by JSON Patch; 646 diagnostic codes, quickfix coverage gated in CI | archived repo | quickfix coverage as a CI gate (idea 3) |
| AILANG | Ver | row-polymorphic effects, capabilities granted per run (`--caps`) | v0.64, very active | MCP tools, Claude plugin, skills |
| Aver | Ver | intent, effects and `verify` blocks; export to Lean 4 and Dafny; `aver context --budget` | v0.38, 78 stars | `aver agent-connect` writes a skill (idea 2); budgeted context (idea 6) |
| BHC/hx | Ver | a Rust toolchain wrapping GHC; not a new language | v0.11 | nothing |
| Codex (Cobblestone) | Ver, Orc | self-hosted on bare metal; dependent, linear and effect types | 19 stars, no release | a dependently-typed neighbour |
| Cohesive | Ver | .NET library for system definitions; not a language | 6 stars | nothing |
| Gooo | Ver | metaprogramming to Go with declared choices and replay | experimental | nothing |
| Hale | Ver, Orc | components ("loci") checked against architectural claims, with countermodels | 45 stars, active | `hale doc --json`, MCP server |
| Intent | Ver | `requires`/`ensures`; Z3 optional, runtime checks always | v0.4, 8 stars | nothing beyond what we have |
| Jacquard | Ver, Orc | effect rows as a run-time authority manifest; hash identity; multi-shot handlers | 123 stars, "research prototype" | the closest in shape to us (abilities, handlers, hashes); reviewer approval names a hash (idea 1) |
| Lom | Ver | the repair loop as the reason to exist: stable codes, graded fixes, `lom explain`, RepairLoopBench | v1.18, 3 stars | ideas 3, 4 and 5 |
| Modula-9 | Ver, Syn | checks that can't be switched off; differential gates against goldens | v0.29, 0 stars | "a gate never regenerates its own expectations" |
| MoonBit | Ver | general-purpose; LLM4Code 2024 paper on type-aware token sampling | the most mature (core 1,267 stars) | sampling needs the decoder: left out |
| Muro | Ver | affine dependent types; `spec` / `evidence` / `run` wall; nothing inferred | v0.22, 5 stars | our nearest relative; challenges our automation push (section 6) |
| NanoLang | Ver, Syn | mandatory `shadow` test per function; Coq-proved core calculus | v5.0, 635 stars | a mechanised core (section 6) |
| Pact | Ver | `intent` strings, `needs` effects, errors as types; `pact mcp` | 2 stars, dormant since April | nothing |
| Prove | Ver | verbs as intent; refinement types; licence bans AI training | v1.3; no repo found | nothing (its AI stance is the opposite of the catalogue's) |
| reqlan | Ver, Syn | requirements as a linked graph checked for dangling links; not a programming language | 10 stars | nothing |
| SEMAPRAX | Ver, Orc | stable `@id` identities; semantic patches bound to the revision inspected | v0.10 beta, 25 stars | bounded context queries (idea 6) |
| Sigil | Ver | declared effects must equal inferred effects; `sigil spec` for review | 2 stars, no release | spec as a compiler output (idea 1); exact effect rows (idea 7) |
| Thermite | Ver, Syn | per-obligation assurance ladder (reconstructed, proved, bounded, runtime, trusted) | 56 stars | a proof-coverage report (idea 8) |
| Vera | Ver, Orc | mandatory contracts; Z3 with runtime fallback; De Bruijn slots; LLM calls as an effect | v0.2.8, 426 stars | codes carry description, rationale, fix and spec reference (idea 3) |
| Vow | Ver | contracts discharged by ESBMC; compiler writes its own Claude skill | v0.11, 9 stars | skill shipped by the compiler (idea 2) |
| Zero | Ver, Syn | Vercel Labs; semantic graph as the program; version-matched skills | v0.3.4, 5,474 stars, quiet since Sept | `zero skills get` (idea 2); `fix --plan --json` [site] |
| Boruna | Orc, Ver | deterministic workflow VM; hash-chained evidence bundles | v4.2, 9 stars | nothing |
| Fabro | Orc | Graphviz workflows routing steps to models; not a language | 1,920 stars | nothing (it is our lanes, as a product) |
| Kujo | Orc | scripting language with replayable AI calls | v1.10, 7 stars | nothing |
| Lumen | Orc | Markdown-native workflows; grants on tool calls | 2 stars | nothing |
| Marsha | Orc | English descriptions compiled to Python by an LLM | inactive since 2023 | nothing |
| Pel | Orc | Lisp-like agent orchestration with capability limits in the grammar | paper (arXiv 2505.13453) | nothing |
| Plasm | Orc, Syn | typed API graphs, dry-run plans | v0.7, 9 stars | nothing |
| Quasar | Orc, Ver | Penn: effect-annotated tool calls, conformal bounds | paper (arXiv 2506.12202) | nothing |
| Plumbing | adjacent | typed wiring of agents in a monoidal category | blog post; no repo found | nothing |
| Koru | unclassified | Zig superset with event continuations; README never mentions agents | 42 stars | nothing |
| Spec | unclassified | language-agnostic IR for agent teams | proposal | nothing |
| Valea | unclassified | systems language with `check --json` and `ast --json` | 6 stars, quiet since March | nothing |

**Overall picture.** Most entries are less than a year old, single-author, and have under 50
stars; several were written largely by agents (AILANG, Lom, Sever, M9, LLMLang say so). Claims
of token savings or agent success are nearly all self-measured on one or two programs; Lom's
RepairLoopBench is the only careful, published evaluation I found. A few entries aren't
languages (Cohesive, Fabro, reqlan, BHC/hx) and one doesn't mention agents (Koru). Two patterns
recur across camps and are the useful part for us: **diagnostics as an API** (stable codes,
JSON, fix plans: Codong, Faber, Lom, Vera, X07, Zero, Valea) and **agent instructions shipped
with the toolchain** (skills, llms.txt, AGENTS.md: ilo, Aver, Vow, Zero, Muro, Vera, Tacit,
AILANG).

## 3. Ideas worth taking, ranked

Value: **A** = agent-visible (for AI agents writing Stitchwort), **U** = user-visible (for
people). Size is a rough guess in lane time, from similar past tickets.

### 1. Statements as the reviewed surface, pinned by hash (A, U; small to medium)

**What.** Jacquard hashes definitions by canonical structure so "a reviewer's approval name[s]
exact canonical code" [own: README]; Sigil's humans review `sigil spec`, the contract surface,
not the code [own: README]; Separan fails CI when a change falls outside an allowed edit scope.

**In Stitchwort.** Two pieces. (a) `stitchwort spec NAMESPACE`: every theorem's statement and
every definition's signature, no proofs or bodies, for review. (b) A pin file of approved
statement hashes (the type hash `stitchwort hash` already prints), checked by `audit`: a pinned
theorem whose statement hash moved fails. This is the mechanism behind D3688 ("never edit an
acceptance theorem"), which today is a rule in CLAUDE.md enforced by review.

**Close already.** `stitchwort hash` gives a statement-only hash; `trial-edits
--same-statement` and `--proofs-only` check edits keep statements (crates/cli/src/main.rs,
`TrialEdits`); `audit` stage 2 (`--base REV`, `--challenge FILE`) is designed in
`docs/syntax.md` "Auditing theorems" and agentic-proving.md §8 rank 1, not built.

**Why first.** Our costly mistake is a weakened statement (D3682), and this makes it a failing
check instead of a reviewer's catch.

### 2. A version-matched agent guide shipped by the binary (A; small)

**What.** `zero skills get agent|language|stdlib` prints guidance "pinned to the installed
compiler version" [own: zerolang README]; Vow's `vowc build` writes `.claude/skills/vow/` from
the running binary; Aver's `agent-connect` writes a skill and an AGENTS.md section; ilo ships a
Claude Code plugin; Muro, Aver, NERD and Faber publish `llms.txt`.

**In Stitchwort.** `stitchwort agent-guide` (or `skill`) printing a short guide built from the
proving guide's rules, the syntax crib (`docs/syntax.md` "Crib for probe files") and the CLI's
agent tools (`check --index`, `goal --at`, `search`, `doc`, `audit`), embedded at build time so
it matches the binary; `stitchwort new --agent` writes it as `AGENTS.md`. An `llms.txt` on the
playground site pointing at the guide.

**Close already.** All the content exists, but it lives in this repo's `docs/` and
`CLAUDE.md`, so an agent outside the repo (or a lane with a stale worktree) has none of it.

### 3. Diagnostic codes as a documented registry, with `explain` (A, U; small)

**What.** Lom's `codes --json` exports all 46 codes and `lom explain CODE` gives long-form
documentation [own: README, v1.15]; Vera's codes carry "description/rationale/fix/spec_ref"
[own: README]; Lume writes a page per code; X07 gates quickfix coverage of its 646 codes in CI.

**In Stitchwort.** `stitchwort explain E-TYPE-MISMATCH`: what the code means, a minimal
failing example and its fix, and links; `stitchwort explain --list --json`. The examples are
checked, as the guide's are. Optionally a test that every code the compiler can emit has an
entry.

**Close already.** Codes exist on every diagnostic, and `docs/core.md` "Error codes" has a
one-line table (51 rows); lints have `L-` codes (D3787). Nothing reachable from the binary.

### 4. Apply the fixes we already compute (A; small to medium)

**What.** Lom grades each fix high/medium/low and auto-applies only high-confidence ones under
a written rule, locked by a corpus of 13 fix pairs, five asserting the fix must leave the file
alone [own: README]; X07's `x07 fix --write`; Zero's `fix --plan --json` [site].

**In Stitchwort.** `stitchwort check --fix`: apply every `Certain` fix to the user's files and
re-check; `Check` fixes only with a flag. A fix corpus (broken file, expected file) as tests.

**Close already.** `crates/driver/src/fixes.rs` already computes fixes for errors
(`E-UNKNOWN-NAME` adds an import, `E-NONEXHAUSTIVE` adds arms, `E-UNKNOWN-FIELD`) with
`Applicability::{Certain, Check}`, the same split as Rust's and Lom's, and `check --index`
reports them; `stitchwort lint --fix` applies lint fixes. Only applying error fixes in bulk is
missing.

### 5. Measure the repair loop (A; medium)

**What.** Lom's RepairLoopBench hands models verbatim compiler diagnostics and scores
convergence; its iterative-repair category found a task that 30% of single attempts solved
and 14/14 failures converged once fed the real diagnostic [own: README, 2026-10-28 report].
ilo runs scripted agent personas and files every confusion as a language bug [site].

**In Stitchwort.** A small benchmark: broken `.sw` files drawn from real lane transcripts, the
exact `check` output, and a script that asks a model for a fix and re-checks; scored per code.
It tells us which messages to rewrite first.

**Close already.** We do ilo's half by hand: AoC friction notes drive work (D2427).
agentic-proving.md §8 rank 6 proposed counting E-code frequency and next-attempt fix rate from
lane transcripts; I found no ticket title for it on the board.

### 6. A token-budgeted context pack (A; small)

**What.** `aver context --budget 10kb` exports types, effects and intents to fit a window
[site; the README documents `aver context`, I didn't confirm the budget flag]; `lume kb pack --max-tokens N`; SEMAPRAX's
bounded graph queries with depth, node and byte limits [own].

**In Stitchwort.** `stitchwort doc NAMESPACE --budget N`: the namespace's file docs, then
signatures and theorem statements (no proofs), most-used first, cut at N tokens. What a lane
needs when it starts on a namespace it hasn't seen.

**Close already.** `stitchwort doc` on a namespace lists each declaration with its summary;
`doc --json`; `search`. No budget, and theorems are shown per declaration, not as a namespace
digest.

### 7. Declared abilities must be used (U; small)

**What.** Sigil compares declared and inferred effects "for equality, not containment" [site]: its
README says a mismatch either way is an error ("宣言と推論の完全一致", exact match of
declared and inferred) [own], so the spec can't drift.

**In Stitchwort.** A lint, `L-UNUSED-ABILITY`: a function whose declared row has an ability its
body never needs, with a fix that drops it. Containment stays the rule (callers may widen), so
a warning, not an error.

**Close already.** Rows are checked by containment; I found no such lint in `docs/syntax.md`
"Lints".

### 8. A proof-coverage report (U, A; small)

**What.** Thermite records per obligation which engine discharged it, on a ladder from
checked reconstruction down to a runtime check or an explicit trust escape, and reports "the
minimum over the functions in scope, so one runtime-only boundary is not hidden behind a proof
elsewhere" [site].

**In Stitchwort.** `stitchwort audit --coverage NAMESPACE`: for each definition, whether a
theorem mentions it, only examples or tests do, or nothing does; and per namespace the counts.
Proved, tested, untouched.

**Close already.** `audit` judges each theorem; `doc --coverage` counts documentation; `doc`
lists the theorems about a definition. Nothing counts definitions without any.

### Left out, and why

- **Constrained decoding** (Axis's logit masks; MoonBit's type-aware sampler): needs access to
  the model's decoder, which hosted agents like ours don't give.
- **Token-minimal or machine-only syntax** (ilo, NERD, Sever, LLMLang, Magpie; Vera's De
  Bruijn slots): our code is written for people to read (D2363, D2367), and no entry shows
  measured gains beyond one or two programs.
- **JSON or graph as the source** (X07, Tacit, Zero, SEMAPRAX): we keep text files (DESIGN.md
  non-goals); our hashes already give identity without it.
- **Mandatory intent strings or per-function tests** (Aver, Pact, Sigil, NanoLang): prose
  intent isn't checked against anything in most of them, and mandatory tests on trivial
  functions are noise; our docs and examples are already attached by name.
- **Proof export to Lean or Dafny** (Aver): we have our own kernel.
- **Run-time capability grants** (AILANG `--caps`, Jacquard `--allow`, Mog): `main`'s row is
  already a static manifest; a run-time flag adds little for programs we compile ourselves.
- **LLM calls as an effect** (Vera, NERD, Kujo), workflows, evidence bundles, approvals (the
  orchestration camp): outside what Stitchwort is for.
- **An MCP server**: see section 6.

## 4. What we do that they don't

For positioning (the web page, a catalogue submission):

- **Proofs checked by a small kernel, in the language.** Most verification entries check
  contracts with an SMT solver (Vera, Intent, Thermite), a bounded model checker (Vow, which
  doesn't prove unbounded inputs), or at run time. Only Muro and Codex have dependent types;
  Muro's checker is mirrored in Agda for a fragment, Codex's is self-hosted on bare metal.
- **Totality as a guarantee.** A function without `Partial` terminates. Of the 52, only
  Muro's `run` terms (structural recursion) carry a comparable promise; AILANG drops loops but
  keeps general recursion.
- **False statements caught before proving.** The counterexample search on a failing or `?`
  theorem, and `audit`'s vacuity check, find wrong statements, the failure the verification
  camp worries about most. Aver's sampled `verify --hostile` and Vow's model-checker
  counterexamples are the nearest.
- **Agent tooling at the level of proofs**: `goal --at`, `search` by type, `search --at` for
  what closes a `?`, `audit`, `rename` and `trial-edits` that report every declaration whose
  meaning (hash) changed. The catalogue's agent tooling stops at diagnostics and fixes.
- **Effects with handlers and content hashes together.** Jacquard is the only entry I found
  with both; Unison is the common ancestor.
- **A body of real programs with proofs**: four years of Advent of Code, a roguelike, a
  self-hosted formatter with proofs. No entry shows proved application code at that scale.
- **Runs in the browser with the proofs**: the playground checks proofs and runs programs in
  WebAssembly. Lom and Hale have playgrounds; neither checks proofs.

## 5. A note on getting listed

If Matt wants Stitchwort in the catalogue (submissions go through
[CONTRIBUTING.md](https://github.com/aallan/agentlanguages/blob/main/CONTRIBUTING.md)), the
bar is stated design intent. The README's first line and DESIGN.md's goals would need a
sentence on agents as authors, which describes how the project is actually built. That is
Matt's call, and not one this note makes.

## 6. Findings that touch past decisions

Flagged only; none is reopened here.

- **D2041 (no MCP server; the agent interface is a CLI with JSON).** About a dozen entries ship
  an MCP server (AILANG, Pact, Hale, Magpie, Canlang, Boruna, hx, reqlan, Plasm, Cohesive, Sever,
  LLMLang). D2041's premise still holds for our lanes, which are shell agents; the evidence is
  that outside users' agents now expect one. The decision said "revisit if a non-shell agent
  is adopted", and that hasn't happened.
- **Automation in proofs (byFacts, the walk step, `rewrite repeatedly`).** Muro bets the
  other way: "no implicits, unification, metavariables or tactics, so every type and proof
  step an agent produces is on the page" [own]. Its argument is that the agent bears the cost
  and the reader gets everything spelled out. It is a stance with no measurement, and our
  decision (remove detail a tactic could do, readable over short) already weighs the same
  thing; noting it as the clearest opposite position.
- **The kernel spec is prose, not mechanised.** NanoLang proves its core calculus in Coq (193
  theorems, no `Admitted`), Muro mirrors its checker in Agda for a fragment. Both prove much
  less than the whole language. Our kernel is specified in `docs/core.md` and audited by
  reviews; no decision rules a mechanisation in or out, so this is a gap to know about rather
  than a reversal.
- **Agent guidance lives in the repo, not the toolchain** (idea 2). Not a decision, but our
  practice; four entries make the opposite choice deliberately, so guidance can't drift from
  the binary.
