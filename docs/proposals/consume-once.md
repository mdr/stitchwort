# SW-5899: "read many, consume once" for arrays

Research note (paper lane, 4 Dec 2026). Probes ran with main's release binary; the probe
project is `probe/` beside this file. Claims about other systems carry a tag: **[fetched]**
(I read the page this session), **[search]** (a search summary of the source, not the page
itself), **[arrays.md]** (taken from docs/proposals/arrays.md §2, not rechecked), or
**[unverified]**.

## Summary

**The problem.** `array.set i x` is O(1) only when nothing else holds the array. Keep the
old version by accident and each `set` copies the whole array, and nothing fails: a
5,000-element array changed 5,000 times makes 25 million element copies where a threaded
loop makes 5,000 writes [probes D and E below; array-costs.md §3.1].

**The answer in one paragraph.** What Matt describes is neither linear types nor Rust
borrowing in full. It is the small middle that Futhark calls *observe many, consume once*
and Swift calls a `consuming` parameter with explicit `copy`. Stitchwort is unusually well
placed for it, for one reason: a copy never changes what a program means, and the runtime
keeps its copy as a fallback. So the rule is a *performance contract*, not a soundness
feature. It can live in the elaborator, the kernel never hears of it, no term or hash
changes, and uses of an old version inside proofs are free, because proofs are erased.
In Rust, Clean, Linear Haskell and Cogent the type rule is what makes the in-place write
*correct*, which is why they need it in the core type system. Stitchwort does not.

**What I recommend.** Build it in two steps and decide the second from data.
1. A warning, from the same last-use analysis D3949's option (d) needs anyway: "this `set`
   copies the array, because `counts` is used again on line 14". It refuses nothing.
2. Only then decide whether to have a declared `consume` marker that makes it an error.
   The repo's own code says the hard part is real: 4 of the 10 program sites that change an
   array do so inside a callback passed to `foldLeft`, which is exactly where Futhark's
   author says the approach "does not interact well".

**The orchestrator's hypothesis** (Futhark-style, checked by the elaborator, proof uses not
counting) holds up, with two amendments: enforcement level is a free choice here (warning
or error), and a marker design must put consumption into function types from the first
day, or half of today's array code is refused.

## 1. What other systems do

### 1.1 Check of the four families I was given

| Claim | Verdict |
| --- | --- |
| Lean 4 and Koka update in place when the reference count is 1; Stitchwort does roughly this | Right. Lean's tool for the cliff is `dbgTraceIfShared`, which prints when its argument's count is above one; a Zulip thread shows the probe itself creating the sharing it reports, after the compiler hoisted it **[search: Lean reference "Reference Counting"; Zulip "Using dbgTraceIfShared correctly"]**. "Counting Immutable Beans" itself **[arrays.md]**. |
| Lorenzen and Leijen say reuse is fragile | Right. "Reference Counting with Frame Limited Reuse" (ICFP 2022): "current implementations of reuse analysis are fragile with respect to small program transformations" **[search: MSR page]**. |
| Linear Haskell, linear-base arrays | Right, with a point that matters: linearity there is a property of a *function's use of its argument*, not of a value being unshared. So an array must be born inside a scope, `alloc :: Int -> a -> (Array a %1 -> b) %1 -> b`, and even reads thread it: `get :: Int -> Array a %1 -> (Ur a, Array a)` **[fetched: linear-base 0.8.1 docs]**. Explicit copy exists (`dup2`). |
| "Linearly Qualified Types" is about aliasing | Loose. It adds *linear constraints*, implicit linear arguments the solver threads for you, to cut the plumbing above; its subtitle is "generic inference for capabilities and uniqueness" (ICFP 2022; an extended version appeared April 2026) **[search: arXiv 2103.06127, 2604.21467]**. |
| Idris 2 quantities 0/1/ω; 0 is for proofs | Right. 0 is erased and "can still reason about it in types"; 1 is exactly once; no annotation is unrestricted. The tutorial leaves quantity polymorphism and how `Functor`/`Monad` should treat quantities as open questions **[fetched: Idris 2 "Multiplicities"]**; Brady's paper says separate operators are needed per quantity **[search: arXiv 2104.00480]**. `Data.Linear.Array` **[arrays.md; my search didn't confirm it]**. |
| Rust: moves, explicit `clone`, borrowing | Standard; not fetched this session **[unverified here]**. |
| Futhark: `*` consumes, `copy` explicit, bad with higher-order functions | Right **[fetched: Henriksen's blog, 13 June 2022]**. Details in 1.2. |

### 1.2 Futhark, the closest match

From the author's own account **[fetched]**:
- `*a -> b` consumes its argument; `a -> *b` returns something with no aliases. An array
  may be observed any number of times, then consumed once; "before" and "after" are the
  evaluation order. `let B = A with [i] = v` followed by `A[i]` is refused; the other order
  is fine.
- Aliases are tracked by simple rules of syntax (a `let` aliases, an `if` aliases both
  branches, a literal aliases nothing), within one function only. Function types must
  therefore state consumption and whether the result is fresh.
- Aliasing "never" changes what a program means, and "an alias-related type error can
  *always* be fixed by copying". This is the property Stitchwort shares.
- Higher-order functions are the weak point. `apply : (a -> b) -> a -> b` can't take a
  consuming function; a second `capply : (*a -> b) -> *a -> b` is needed. A lambda may not
  consume a variable it captures, since `map` might call it many times. The compiler's
  error is "non-consuming higher-order parameter", with the suggested fix of a copy
  **[search: Futhark error index]**. The post suggests an effect system would be the proper
  fix.
- Result aliasing is all or nothing ("either a function result aliases *nothing* or it
  aliases *all* arguments"), and the author regrets the names "uniqueness" and "in-place
  update".
- It comes from Clean's uniqueness types, which mark a value as the only reference
  **[arrays.md: Barendsen and Smetsers 1996]**; Futhark moved to consumption because it
  wanted many reads before the one write.

### 1.3 What my four families missed

| System | What it guarantees | Ergonomics | Proofs and dependent types |
| --- | --- | --- | --- |
| **Koka `fip`** (Lorenzen, Leijen, Swierstra, "FP²", ICFP 2023) | A keyword: a static check that a function is fully in place, with no allocation and constant stack. The runtime still reuses dynamically through Perceus **[search: MSR]** | Opt-in per function, on top of counts: the same layering as a Stitchwort warning or marker | none |
| **Swift** `borrowing` / `consuming` (SE-0377, in 5.9), noncopyable types (SE-0390) | A `consuming` parameter is owned by the callee. A parameter with either modifier is *not implicitly copyable* in the body; a copy is written `copy x` **[fetched: SE-0377]** | Opt-in on ordinary copyable types; modifiers appear in function types; for copyable types function values convert between conventions, for noncopyable ones they must match | none |
| **OCaml modes** (OxCaml; "Oxidizing OCaml", ICFP 2024; "Data Race Freedom à la Mode", POPL 2025) | `unique` / `aliased` for values, `once` / `many` for closures: a closure that consumes a unique value can be called once. Used at Jane Street. But the page says in-place overwriting "hasn't been implemented yet", and notes a limitation that "makes it unsound to use uniqueness with pattern-matching" **[fetched: oxcaml.org uniqueness intro]** | Modes are inferred, with defaults that leave old code alone; the once/many axis is the price of closures | none |
| **Hylo** (was Val), mutable value semantics | Four parameter conventions, `let` (default), `inout`, `sink`, `set`; `sink` consumes, and a moved-from value's life ends **[search: Hylo docs]** | No references in the language at all; values only | none |
| **Mojo** | `read` (default), `mut`, `var` (owned), `out`; a caller hands over ownership with `x^`, and without it a `var` argument is copied implicitly **[search: Mojo manual; renamed from `borrowed`/`inout` in 24.6]** | Copy by default, move on request: the opposite default to Futhark | none |
| **Austral** | Strict linear types plus lexical borrowing; the checker is about 600 lines **[search: Borretti's posts]** | Deliberately simple and strict: a linear value must be consumed exactly once | none |
| **Granule** | Graded modal types; "Linearity and Uniqueness: An Entente Cordiale" (ESOP 2022) separates the two ideas, and "Functional Ownership through Fractional Uniqueness" (OOPSLA 2024) derives Rust-style borrows from them **[search]** | Research language | grades can be indexed; no proofs of programs |
| **Vale** | One owner per object; other references are checked at run time by generation numbers, which static analysis and regions can remove **[search: vale.dev]** | Run-time check as the default, static as the optimisation | none |
| **Cogent** | Uniqueness types give each program two meanings, a pure one for proofs and an in-place one for C, with a generated Isabelle refinement proof between them (JFP 2021) **[search]** | Restricted on purpose; total, no recursion in the language | The closest relative in spirit: prove about the pure meaning, run the destructive one. There the link is a proof; in Stitchwort it is the trusted natives |
| **ATS** | Linear "viewtypes": a type paired with a linear proof ("view") that something lives at an address; proofs are erased **[search: ATS book]** | Famously heavy | linear *proofs* in a dependently typed language, the opposite choice to Idris's quantity 0 |
| **Verus** (Rust plus proofs) | Three modes: `exec`, `tracked`, `ghost`. "Ghost code is not checked for linearity and borrowing"; executable code is **[search: Verus guide, "Variable modes"; Lattuada et al.]** | — | The precedent for "uses inside proofs don't count" in a verifier with ownership |

### 1.4 What the literature says, in four sentences

- Two ideas get confused: *linear* (this function uses its argument once) and *unique*
  (nothing else refers to this value). In-place update needs the second. Linear Haskell and
  Idris have the first, so their arrays need a scope function; Clean, Futhark and OCaml
  have the second (Marshall, Vollmer and Orchard, ESOP 2022 **[search]**).
- Every static system pays at higher-order functions: Futhark needs two `apply`s, OCaml a
  second mode axis for closures, Idris and Linear Haskell multiplicity polymorphism (which
  Idris lacks).
- Systems with reference counts (Lean, Koka, Roc) pay nothing in types and get the silent
  cliff; the newest work (Koka's `fip`, Swift's modifiers) adds an *opt-in static check on
  top of* counting. That is the state of the art for a language shaped like Stitchwort.
- With proofs, the working rule is that specification-only uses are exempt (Idris's 0,
  Verus's ghost).

## 2. Stitchwort today

- **How the runtime decides.** `set`, `push` and `pop` take the array by value
  (`ArrayNative::consumes`, crates/rt/src/natives.rs:891-898). `unshared`
  (crates/rt/src/prims.rs:902-922) asks `Rc::get_mut`: if this is the only reference it
  writes in place, otherwise it clones the buffer and counts the copy. The end-of-run note
  needs 10 copies of 1,000 or more elements (prims.rs:850-853) and is printed only by
  `run` (crates/rt/src/run.rs:346).
- **Whether a reference is the last** is decided by the bytecode compiler's moves and by
  borrow inference over bytecode (crates/rt/src/borrow.rs:1-60): a pipeline of
  optimisations, not a rule a user can read.
- **The kernel needs nothing.** To the kernel an array is `{ toList: List a }` and `set`
  is `List.set` (crates/elab/src/std/Array/Array.sw:31, :79). A consume rule constrains
  which well-typed programs we accept *for cost reasons*; it adds no term form and no
  conversion rule, so docs/core.md and every hash stay as they are. A bug in the checker
  costs speed (the runtime copies), never correctness. Extraction needs nothing new either:
  the natives already consume.
- **The elaborator already has the walk.** `time.rs` derives `f.time` from the checked
  body in strict evaluation order (crates/elab/src/time.rs:7-17) and already knows which
  subterms are proofs (`mark.is_proof()`, time.rs:2230-2252). D3949's option (d) adds
  last-use tracking to that walk. A consume check is the same analysis with a different
  output.
- **Proofs about old versions keep working.** They are statements like
  `(array.set i v).get j = array.get j` (Array.sw:193-239) and they mention the old array
  freely. All of that is erased (docs/core.md:108, :232). Two checks:
  - `Graph.IndexTable.setAt` (std/Graph/Search.sw:425-432) writes `cells = cells.set i …`
    and then uses the old `cells` in two proof fields (`Array.sizeSet cells i …`,
    `setNumbered index cells …`). It runs in place today.
  - Probe C does the same in a small function: 0 copies.
  So the rule is: an occurrence in an erased position (a proof, a type, an argument for a
  proof parameter) is not a use. This is Idris's quantity 0 without the quantity.
- **The cost model.** D3949 (d) is the *inferred, non-enforcing* form of this idea: charge
  1 where the derivation sees a last use, `size + 1` elsewhere (array-costs.md §3.4). The
  two relate like this:
  - same analysis, three outputs: a charge (D3949), a warning (option B below), an error
    (option C);
  - with only (d), a share shows up as a `size + 1` term in `f.time`, which a person sees
    only if they read or prove a bound. A warning tells everyone, at the line;
  - with an enforced marker, the charge rule gets simpler: `set` is 1, `copy` is
    `size + 1`, and there is no "else" case at marked sites.
  D3949 should be answered on its own merits; nothing here changes its recommendation.
- **Closures and higher-order functions.** Probe A, `foldLeft` with a callback that does
  `acc.set i (acc.getOr i 0 + 1)`, makes 0 copies: the runtime threads the accumulator
  through the callback today. A static rule must be able to say why: `foldLeft` hands its
  accumulator to the callback at its last use. Ability handlers are harder: handler state
  is updated in place by the same dynamic test (crates/rt/src/effect.rs:334, :420-481),
  and a resumption may run more than once, which shares whatever it captured
  (arrays.md §3.2, U5). I did not probe handlers.
- **JS.** An array is a version array; reading an old version costs the number of changes
  since (Array.sw:15-20). A program the consume rule accepts never reads an old version at
  run time, so on JS every operation it performs is O(1) too. The rule closes
  array-costs.md's finding 3 for accepted programs.

## 3. Probe of the repo

### 3.1 Run-time probes (`probe/src/Probe/Main.sw`, 5,000 elements, 5,000 changes)

| Probe | Shape | Copies |
| --- | --- | --- |
| A `foldPush` | accumulator changed inside a `foldLeft` callback | 0 |
| B `recordField` | `{ …, seen = game.seen.set n game.turn }`, array in a record field | 0 |
| C `proofUse` | old version used only in a proof (`rewrite Array.sizeSet a i 1 then h`) | 0 |
| D `late` | `let b := a.set i 1` then `a.getOr i 0` | 5,000 (note printed) |
| E `capture` | a closure over `a`, called after `a.set` | 5,000 (note printed) |

"0" means no note, so strictly fewer than 10 large copies. D is cured by moving the read
above the `set`; E by reading before, or by a copy.

### 3.2 Every program site that changes an array

Arrays are used in few places: AoC 2026 day 4, 2020 day 15, 2018 day 3, `Aoc.Common.Grid`
(read-only), std's `Array` and `Graph.Search`. `games/rogue` has none. I read each site
outside proofs (10 sites in 8 definitions, plus std's tests):

| Site | Shape | Under a consume-once rule |
| --- | --- | --- |
| Day04.sw:39-47 `mergeFrom` | parameter read by `getOr`, then `set`, passed on; callers pass fresh arrays | accepted as written |
| Array.sw:93 `modify`, :99 `swap` | `get` then `set` on the parameter | accepted as written |
| Graph/Search.sw:425-432 `IndexTable.setAt` | record taken apart, `cells.set`, old `cells` in proofs | accepted, given the erased-use rule |
| Day15.sw:51-52 `Game.say` | `game.lastSeen.set game.last game.turn` inside a new record | accepted only with a rule for fields of a consumed record |
| Periodicity/Transform.sw:23-24, :28-34, :35 | `push` and two `set`s on a `foldLeft` accumulator, in callbacks | accepted only if a callback may consume its parameter |
| Year2018/Day03/Fabric.sw:25 | `counts.modify …` on a `foldLeft` accumulator | same |
| Graph/Search.sw:717 `relaxEdges` | `costs.set best next …` where `costs` is a record of functions over an abstract table type `t` | the checker can't see an array here at all; needs the marker in the field's function type, or stays unchecked |
| Array.sw:299-300 (tests) | `Array.example.set 1 7` on a top-level constant | needs a `copy`, or constants are exempt |

Tally: 4 accepted as written; 1 needs a record-field rule; 4 need consuming callbacks; 1
family is behind an abstract type; 2 test lines need a `copy` or an exemption. **Genuinely
shared in program code: none.** Not inspected line by line: the later `costs.set` lines in
Search.sw (:732-:1309), which mix definitions and theorems. The sample is small (three AoC
days), so the proportions are an indication, not a measurement.

The lesson is in the middle rows. A first-order rule like Futhark's accepts under half of
what the runtime already does in place.

## 4. Options, lightest first

Common to all: `Array.copy`, a std function that is the identity to proofs
(`array.copy = array` by computing) and an O(n) fresh buffer at run time; and the rule that
erased positions don't count.

### A. Better run-time reporting (no static check)

- *End state:* the copy note also comes from `stitchwort test`, counts total elements
  copied (not only copies of 1,000+), and names the definition that copied.
- *Refuses:* nothing. *Proofs, cost model:* untouched.
- *Limits:* only on runs that happen, at sizes that happen. It is array-costs.md finding 2
  and worth doing whatever else is decided.

### B. Inferred last use, with a warning

- *End state:* the analysis D3949 (d) builds gives each consuming call a verdict. Where the
  verdict is "copy", the elaborator warns, in `check`, the editor and the playground:

  ```
  [W-ARRAY-COPY] this `set` copies `counts` (O(size)): `counts` is used again on line 14
    hint: read what you need before the `set`, or write `counts.copy.set …` to say the copy is meant
  ```

  Reasons it can name: used later, captured by a lambda, a field of a record still in use,
  a constant, passed to a callback not known to own it.
- *Syntax:* none new except `.copy`, which silences the warning and states intent.
- *Refuses:* nothing, so no proved tool accepts less (D3688 is not engaged).
- *Proofs:* untouched. *Cost model:* identical verdicts to D3949 (d), so a warning appears
  exactly where `f.time` gains a `size + 1`.
- *Higher-order functions:* handled by inferred summaries ("`foldLeft` passes its
  accumulator to `f` at last use"), the way time.rs already gives each function parameter
  a cost parameter (time.rs:28-30). Where the analysis can't tell (a function out of a
  record, as in `Graph.Costs`), it stays silent or says "may copy" at lower severity; that
  choice is the build lane's.
- *Limits:* it is inference, so a refactor far away can add a warning here; and a warning
  can be ignored.

### C. An opt-in `consume` marker, enforced

- *End state:* a parameter can be declared consuming; std marks `set`, `push`, `pop`,
  `modify`, `swap`. Passing something that is not at its last use is an error unless
  copied. Spelling is Matt's; as an illustration only:

  ```
  def Array.set (consume array: Array a) (index: Nat) (value: a): Array a
  def List.foldLeft (xs: List a) (initial: b) (f: (consume b) → a → b): b

  [E-CONSUMED] `counts` was consumed by `set` on line 12 and is used again here
    hint: `counts.copy.set …` keeps both versions, at the cost of one copy
  ```
- *It must cover, from the first version* (from §3.2): the marker inside function types;
  a lambda consuming its own parameter; a field of a record that is itself consumed; an
  exemption or implicit copy for constants; markers on fields of records of functions.
  Polymorphism over "consumes or not" (Futhark's two `apply`s) can be avoided because the
  marker is a promise about cost, not about meaning: a consuming function may always be
  passed where a plain one is wanted, and the warning from B reports the copy that follows.
  Swift does the same for copyable types.
- *Refuses:* programs that share at a marked parameter without `copy`. All of them are
  fixed by a `copy`. This is a language rule in the elaborator, not a narrowing of a proved
  tool, but both formatters need the syntax (`tools/fmt` to the degree its slices reach).
- *Proofs:* untouched; the marker is not in the kernel term, so statements and hashes
  don't change. Whether the marker is part of a definition's *interface hash* is a design
  question for the proposal.
- *Cost model:* `set` = 1 everywhere it is accepted; `copy` = `size + 1`. Simpler and
  stronger than (d): a bound can't hide a copy because there is none to hide.
- *Other types:* the marker is generic, so one mechanism covers any type whose runtime
  form is a buffer. See §5.

### D. A quantity or mode in the kernel

- *End state:* every binder carries a quantity (Idris 2's 0/1/ω) or a mode (OCaml), checked
  by the kernel.
- *What it buys over C:* the kernel, not the elaborator, vouches for "consumed once". That
  matters where the property is needed for *soundness* (Rust, Cogent). Here it never is.
- *Cost:* the kernel's typing rules, the unifier, core.md, every std signature that passes
  an array through a polymorphic function; and the unsolved problem of quantity
  polymorphism, which Idris 2 still lists as open. arrays.md set this aside (U6) and
  nothing found here reopens it.
- *Verdict:* not recommended.

## 5. Beyond arrays

- **Arrays** are the one type where sharing changes the *order of growth*: O(1) becomes
  O(n). That is why they come first.
- **`Map`, `Set`, records:** these are trees and cells; an unshared update reuses cells
  (crates/rt/src/reuse.rs:1-40), a shared one allocates new ones along a path. Either way
  it is O(log n) or O(1). Consume-once would save a constant factor, not a cliff. Not worth
  a language rule; the reuse report (D2274) is the right tool.
- **Text builders:** worth a rule only if appending to an unshared text is O(1) amortised
  at run time. I did not establish whether it is (text.rs counts references at :289, but I
  did not read the append path). **[not investigated]**
- **Ability handlers (`State`, `Fail`):** state cells are updated in place under the same
  dynamic test. A static rule would need to know a resumption runs once, which the effect
  row doesn't say today. That is a separate, larger design (one-shot handlers).
- So: one mechanism (option C's marker) *could* cover every buffer-backed type, and today
  that set is arrays, possibly text. Design the marker generically; apply it to arrays.

## 6. Recommendation and stages

Build B. Decide C after B has run on real code. Skip D.

Why B first rather than C straight away, judged by end state and not by migration cost:
the best end state may well be C, but its design hinges on how often code consumes through
callbacks, records of functions and record fields, and the repo has only about ten sites
to learn from. B produces that data on every array program written from now on, shares all
its machinery with D3949 (d), and is needed under C anyway (C's "a consuming function
passed where a plain one is wanted" reports through B's warning). The proof-tool pilots of
21 Nov are the precedent: map, pilot, compare prediction with outcome, then build.

| Stage | What | Model | Est. (agent time) |
| --- | --- | --- | --- |
| 0 | Option A: copy note from `test`, total elements copied, the copying definition named (array-costs.md finding 2) | Sonnet | 30 min |
| 1 | D3949 stage 3 as already ticketed, built so each consuming call's verdict and reason are kept, not only the charge | Opus (already planned, 2 × 45 min) | +10 min on that lane |
| 2 | Option B: `W-ARRAY-COPY` from those verdicts, `Array.copy` with its lemma, summaries for callbacks (`foldLeft`, `modify`), guide and docs/syntax.md, a warn example per reason | Opus (user-visible language, elaborator) | 45 min |
| 3 | Pilot: every array-using namespace checked once; table of warnings, each classed real / false / unknowable | Sonnet | 20 min |
| 4 | If D3951 is yes: proposal note for the marker (function types, record fields, constants, interface hash, both formatters) | Fable paper lane (hard to reverse, user-visible) | 30 min |
| 5 | Build the marker: syntax, check, std signatures, both formatters, guide | Opus | 2 × 60 min |

Stages 0 and 2 need no decision beyond D3950. Stage 1 waits on D3949.

## 7. D questions

**D3950: warn where a `set`, `push` or `pop` will copy its array?**
*The problem:* keeping an old version of an array turns each O(1) change into an O(n) copy,
silently. Today the only signal is a note at the end of `stitchwort run`, past 10 copies of
1,000+ elements; `test`, the editor and small arrays say nothing.
*The change:* the last-use analysis that D3949 (d) needs for costs also raises a warning at
the line, naming what still holds the array, with `array.copy` to say a copy is meant.
Uses inside proofs don't count. Nothing is refused.
*What it should do:* a share is reported when the code is checked, not when someone
happens to run it at scale. In the repo's array code today it should report nothing
[estimated from reading the 10 sites; 4 of them depend on the callback summaries working].
**[rec: yes, after D3949; if D3949 is answered other than (d), still yes, with the analysis
built for the warning alone]**

**D3951: should the end state be a declared `consume` marker that makes a share an error?**
*The problem:* a warning can be ignored and is inferred, so it can move when distant code
changes; a proved bound still has to carry "or `size + 1`" cases.
*The change:* a marker on parameters (and in function types), on std's array operations
first; a shared argument is an error unless written `.copy`. Elaborator only, no kernel
change.
*What it should do:* no accidental array copy can exist in checked code, and `set` costs 1
in every bound. Its risk is ergonomics at callbacks and records of functions, where 5 of
the repo's 10 sites sit.
**[rec: not yet. Decide after stage 3's pilot; a proposal note (stage 4) comes before any
build]**

## 8. Findings

1. **D3949 (d) doesn't say how a callback's own parameter is treated.** array-costs.md
   §3.4 charges 1 for "a parameter that this definition owns". For `acc` in
   `foldLeft blank (acc point => acc.modify …)` ownership depends on `foldLeft`. Day 4's
   scan passes without this, but the same day's `Transform.sw:23-35` and 2018 day 3's
   `Fabric.sw:25` would be charged `size + 1` a step, an O(n²) bound for an O(n) fold.
   Stage 3 of that plan should list them as audit shapes. Worth a line on SW-5884's stage 3
   ticket now.
2. **Std's own tests change a shared constant** (`Array.example.set`, Array.sw:299-300).
   Harmless at 3 elements, but it is the one shape in the repo a strict rule would refuse,
   so any design needs a stance on constants.
3. **`Graph.Costs` hides the array behind an abstract type** (Search.sw:470-484, :717).
   No inferred analysis can warn at `costs.set best …`; only a marker in the field's type
   could. `Graph.distances` with an index is the main std client of arrays, so this case
   should be in any pilot.
4. **`IndexTable.setAt`'s comment** (Search.sw:423-426) records a hand-found sharing trap:
   projecting `cells` and then `rest` would have kept the table alive during the `set`. A
   warning under B would have found it. Good first test case.
5. **Text append and handler state were not investigated**; if text builders matter, a
   15-minute probe of the append path would say whether they have the same cliff.

## 9. Sources

- Futhark: https://futhark-lang.org/blog/2022-06-13-uniqueness-types.html ; error index
  https://futhark.readthedocs.io/en/latest/error-index.html
- Koka: https://www.microsoft.com/en-us/research/publication/fp2-fully-in-place-functional-programming/ ;
  https://www.microsoft.com/en-us/research/publication/reference-counting-with-frame-limited-reuse/
- Lean: https://lean-lang.org/doc/reference/4.27.0/Run-Time-Code/Reference-Counting/ ;
  https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Using.20dbgTraceIfShared.20correctly.html
- Linear Haskell: https://hackage-content.haskell.org/package/linear-base-0.8.1/docs/Data-Array-Mutable-Linear.html ;
  https://arxiv.org/abs/2103.06127 ; https://arxiv.org/abs/2604.21467
- Idris 2: https://idris2.readthedocs.io/en/latest/tutorial/multiplicities.html ;
  https://arxiv.org/abs/2104.00480
- Swift: https://github.com/apple/swift-evolution/blob/main/proposals/0377-parameter-ownership-modifiers.md
- OCaml: https://oxcaml.org/documentation/uniqueness/intro/ ;
  https://blog.janestreet.com/oxidizing-ocaml-ownership/ ;
  https://icfp24.sigplan.org/details/icfp-2024-papers/19/Oxidizing-OCaml-with-Modal-Memory-Management
- Hylo: https://docs.hylo-lang.org/language-tour/functions-and-methods
- Mojo: https://docs.modular.com/mojo/manual/values/ownership
- Austral: https://borretti.me/article/how-australs-linear-type-checker-works ;
  https://austral.github.io/spec/spec.html
- Granule: https://link.springer.com/chapter/10.1007/978-3-030-99336-8_13 ;
  https://arxiv.org/abs/2310.18166
- Vale: https://vale.dev/linear-aliasing-model
- Cogent: https://www.cambridge.org/core/journals/journal-of-functional-programming/article/cogent-uniqueness-types-and-certifying-compilation/47AC86F02534818B95A56FA1A283A0A6
- ATS: https://ats-lang.sourceforge.net/DOCUMENT/INT2PROGINATS/HTML/x3418.html
- Verus: https://verus-lang.github.io/verus/guide/reference-var-modes.html ;
  https://arxiv.org/abs/2303.05491

## Working friction

- **arrays.md already had a prior-art section and a rejected option (U6) on exactly this.**
  The brief pointed at array-costs.md only; I found arrays.md §2 and §3.2 by listing
  `docs/proposals/`. About 2 minutes, and it saved more than that. A brief line "prior
  work: arrays.md §2, §3.2 U6, §6.1" would have started me there.
- **arrays.md cites `compilation.md` and `in-place-reuse.md`, which are not in
  `docs/proposals/`.** I couldn't follow U6's "compilation.md already set it aside" to its
  reasons. About a minute. Either the files moved or the links are stale.
- **The system prompt's lane rules (worktree, board, commits) don't apply to a read-only
  paper lane**, and it also says not to write report files while the brief asks for one.
  I followed the brief. No time lost; the same friction the SW-5884 lane reported.
- **Web search summaries often answered half a two-part query.** Splitting each system
  into its own query from the start would have saved three or four calls.
