# Research register

A literature trawl for ideas to steal, one file per cluster (SW-894). Each
file records how it was searched, so it can be refreshed.

| Cluster | File | Screened / carded / read in full / not read | Status (30 Oct 2026) |
|---|---|---|---|
| Effects and handlers | [effects.md](effects.md) | 75 / 11 / 10 + C3 (a manual) / 0 | Audited against full texts |
| Elaboration | [elaboration.md](elaboration.md) | 64 / 20 / 20 / 0 | Redone from full texts |
| Proof automation | [proof-automation.md](proof-automation.md) | 72 / 29 / 25 / 4 | Redone from full texts |
| Kernel and type theory | [kernel.md](kernel.md) | 62 / 27 / 26 / 1 | Redone from full texts |
| Inductive types and recursion | [inductives.md](inductives.md) | 56 / 21 / 21 / 0 | Audited against full texts (11 OK, 8 minor, 0 wrong); C20 and C21 read in the audit; D1912 withdrawn (wrong day 21 assumption) |
| Infrastructure and trust | [infrastructure.md](infrastructure.md) | 68 / 29 / 29 / 0 | Audited against full texts (18 OK, 5 minor, 1 wrong: C1's numbers were the submission copy's); searching finished (12 more queries); C23 read in the audit; C31–C33 added; D2030; C3 (Eris) read in full from the PDF Matt fetched: T2's overwrite half becomes error enumeration, kernel first (D2031) |
| Compilation and runtime | [compilation.md](compilation.md) | 52 / 23 / 22 / 1 | Audited against full texts |
| Agentic theorem proving (SW-909) | [agentic-proving.md](agentic-proving.md) | 69 / 24 / 12 in full + 12 in part / 0 | New 30 Oct; not yet audited; with a friction count from the AoC and rogue notes; D2040–D2041 |
| Congruence closure in `cases` (SW-904, D2000) | [congruence-closure-evidence.md](congruence-closure-evidence.md) | evidence survey of the repo, not literature | New 30 Oct; recommends defer: about 150 sites, about 0 lines saved each |
| Perceus-style in-place reuse (SW-1159) | [in-place-reuse.md](in-place-reuse.md) | evidence survey of the repo (allocation traces), literature from compilation.md C1, C4, C5 plus the Perceus TR | New 3 Nov; recommends a per-site reuse report first, then reuse across small helpers; D2272-D2276 |
| Why compiled Lean is faster (SW-2318) | [lean-runtime-speed.md](lean-runtime-speed.md) | Lean's generated C for the bench/compare ports, our native compiler and runtime, lean4 master | New 7 Nov; binary-trees Lean port invalid (CSE); ranks grid lookup, closure specialisation, inline allocation, compact values; all inferred, to confirm by profile; D3358-D3359 |
| Parser proofs (SW-1611, D2454) | [parser-proofs-literature.md](parser-proofs-literature.md) | 15 / 15 / 8 in part (relevant sections) / 7 abstract only | New 6 Nov; verdict: standard (Reads/Runs = the soundness/completeness pair of Vermillion and Jourdan–Pottier–Leroy); proceed with SW-1584 |
| Typed database access in Scala (SW-7949) | [typed-database-scala.md](typed-database-scala.md) | 7 libraries in depth or brief (Slick, Quill and ProtoQuill, ScalaSql, doobie, Skunk, Magnum, Typr) and 10 more in a paragraph, from their docs, source and issues; ScalaSql's six tasks compiled and run; notes in [typed-database-scala/](typed-database-scala/) | New 24 Dec; five ideas, a comparison table, and what each needs of a language; evidence for SW-7951, no recommendation |
| Typed database access in other functional languages (SW-7950) | [typed-database-fp.md](typed-database-fp.md) | Unison, Haskell, Lean, Ur/Web, Links and verified work on SQL, from docs, source and papers; no code compiled | New 24 Dec; six ideas compared; almost nobody proves a program's own queries |
| Readable, repairable proofs (SW-3583) | [readable-proofs.md](readable-proofs.md) | about 40 sources: 6 read in part from full text (QED at Large, AFP mining, Hammering towards QED, CoqHammer, Isar proofs from ATPs, F*/Verus experts), style guides and manuals, the rest abstracts; AI-prover and Lean-hammer cards reused from agentic-proving.md and proof-automation.md | New 16 Nov; intermediate state on the page or one query away; scorecard of Stitchwort's proofs; R1-R10; D candidates D-a to D-d (proof idea, `show`, hammer experiment, state-don't-chain) |
| Constraint solving libraries (AoC 2026 day 6) | [constraint-libraries.md](constraint-libraries.md) | 12 searches; 11 works carded from abstracts and docs / 0 read in full | New 6 Dec; recommends MCP's split with `Each` handlers, the Coq solver's proof structure, binary links and the weak all-different first |
| JSPI chain of stacks (SW-4893, D3753) | [jspi-stack-chain.md](jspi-stack-chain.md) | no literature search; a write-up of SW-4863 and SW-4870 | New 26 Nov; works in Chrome and Firefox for about 3%, but a sweep over every recursion, undocumented limits, Safari unmeasured, and the measured proofs already fit: not yet |
| Languages for AI agents (SW-5438) | [agent-languages.md](agent-languages.md) | agentlanguages.dev's 52 entries, each project's own README or paper (1 Dec 2026) | New 1 Dec; Stitchwort is in the verification camp; ranks 8 ideas (pinned statement hashes first) and flags D2041 |
| Blood (SW-8905) | [SW-8905-blood.md](SW-8905-blood.md) | blood-lang.org and the anomalyco/blood repository at `c554e7de`, read not run (27 Dec 2026) | New 27 Dec; a systems language with typed services, no proofs; six ideas, first a model library whose verdict is a theorem, then property tests on recorded draws |
| Rattle (SW-9020) | [SW-9020-rattle.md](SW-9020-rattle.md) | the anthropics/rattle repository at `3237c149` (its guide, skill files, threat model and AnTT's trust notes), read not run, and four pages of rattlelearn.com (28 Dec 2026) | New 28 Dec; Anthropic's verified Rust-like language, contracts proved down to the executable; little to borrow in the language; two ideas from its trust reporting: `audit` says what it took from the cache, and an attack on what our statements mean |
| Speed push stage 2 (SW-6710) | [speed-stage2.md](speed-stage2.md) | our stage 0 and stage 1 reports and the runtime's code; 14 outside sources searched by a research agent for the quoted lines (Perceus, frame-limited reuse, both evidence-passing papers, capability-passing style, OCaml's effects, Counting Immutable Beans and Lean's `master`, four GHC papers, mimalloc) | New 12 Dec; nothing measured; ranks cheaper freeing first, then operations in place (Matt's to reopen), inline global reads, the per-call checks, stage 1c; a measurement lane before any of them |

**Summary report:** [summary/literature-review.pdf](summary/literature-review.pdf)
(LaTeX source and bibliography beside it; build with
`nix shell nixpkgs#texliveFull -c latexmk -pdf literature-review.tex` in that folder). It
summarises the seven registers, lists what was already acted on, gives one prioritised list
of recommendations and the open decisions, and cites only sources read in full.

A card marked NOT READ supports no ranking or recommendation. On 29 Oct
several of these files were written from abstracts; the lessons are in
board ticket SW-897.

## What a cluster file holds

1. **Method**: the queries and sources used, with the date. What couldn't be
   reached is listed too.
2. **Screened list**: one line per paper or source: keep, maybe or drop.
3. **Cards**: about five lines per kept paper: citation and link; the claim;
   what Stitchwort could steal; which ticket, note or area it helps; cost
   (small change, kernel change, research project); whether the full text
   was read.
4. **Deep reads**: the top three to five, each mapped onto Stitchwort with
   file references, risks and a next step (a ticket or a design note, never
   code).
5. **Steal next**: ranked by value against effort, then proposed tickets
   (label `research`) and at most a few decisions for Matt.

Claims are labelled as in the rest of `docs/`: **[cited]** (with a link),
**[checked]** (read in the source or our code), **[inferred]**,
**[unverified]**.

## Refreshing

Quarterly, rerun each file's queries limited to the months since its date,
screen the new hits, and add cards. Leave old entries in place and mark any
that are now done or superseded.
