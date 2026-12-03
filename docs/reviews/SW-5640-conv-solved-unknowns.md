# SW-5640: conversion and unknowns solved after a value was made

3 Dec 2026. Paper audit: code read, nothing built or run. Line numbers are
those of `main` at d732b33c4.

## Summary

- **The problem, in everyday words.** While checking a declaration the
  compiler leaves blanks ("unknowns", `?a`) for things it will work out
  later, such as a lemma's implicit type argument. A goal or a hypothesis
  computed while `?a` was blank keeps the blank inside it, even after `?a`
  is known to be `Nat`. The kernel's "are these two the same?" check
  (`conv`) compares blanks by their numbers, so to it `Box ?a` is not
  `Box Nat`, although they are the same by then. A tactic that asks it then
  misses a hypothesis that is sitting in scope, and the user sees a failed
  `byFacts`, `cases` or `arithmetic` for no reason they can find.
- **Counts.** 65 direct calls of `conv` outside the kernel crate (63 in
  `crates/elab`, 2 in `crates/driver`), not counting tests:
  **30 safe, 35 at risk of a wrong "no" only, 0 with a soundness angle.**
  Besides those: 18 calls go through the wrapper `Ctx::conv_now`, which
  already handles this (safe), and three groups reach `conv` inside the
  kernel crate with unknowns live (the kernel used as a typing oracle,
  index unification for `match`, the printer), all wrong "no" only.
- **Soundness.** No concern found. A wrong "no" never proves anything:
  everything the elaborator concludes is checked again by the kernel on a
  term with every unknown filled in, and the few judgements the kernel
  doesn't re-make (derived time statements, instance checks, clause shapes)
  compare values evaluated on the spot, and reject on "no". Confidence:
  high for the argument, medium that I classified every one of the 65
  correctly from a 15-line window each.
- **Recommended fix.** One central change: `conv` itself replaces a solved
  unknown by its solution when it meets one, exactly as `force` (the
  function everything else uses to look at a value) already does. For the
  kernel, which has no unknowns, nothing changes. This fixes all 35 sites
  and the three kernel-crate groups at once, costs nothing where the answer
  is "yes", and lets SW-5622's local fix shrink to a plain `conv`. The
  existing wrapper `conv_now` stays for the rarer second cause (below).
  One decision for Matt: D3890.

## 1. What goes wrong, exactly

An unsolved unknown is the value `Neutral(Head::Meta(m), spine)`. Once `m`
is solved, new evaluations of `Term::Meta(m)` give the solution
(`crates/core/src/value.rs:2379`), and `force` replaces one at the top of a
value (`value.rs:1260`, `needs_forcing` at 3240). A value made earlier
still holds the old node, anywhere inside it.

`conv_step` (`value.rs:5987`) never looks an unknown up. It forces only
glued calls (6291). Two unknowns are equal when their numbers and
arguments are (6249); an unknown against anything else falls to the last
arm (6327), eta, which says "different". So:

- **Cause A, a solved unknown inside a value** (`Box ?a` against `Box Nat`;
  SW-5622's `List.map.failTime [a := ?0 xs] …`): `conv` says no.
- **Cause B, a computation stuck on an unknown solved since**
  (`r.row` made when `r` was unknown): a projection of an unknown is
  unknown-headed, so it is cause A; a definition's `case` stuck on one is
  `Neutral(Head::Def(f), …)`. Two of those are compared by walking their
  case trees again, which forces as it goes (`stuck_on_neutral`, `value.rs:6705`), so
  that pair is probably fine (inferred, not traced); one against a
  constructor is not.

Where stale values come from (all read in the code, not observed):

1. **Hypothesis types, `cx.types[k]`:** stored when the variable is bound
   and never refreshed. A lambda parameter with no annotation, or a `let`
   whose type has an implicit argument solved by a later use.
2. **The goal handed to a tactic:** computed from a function's type before
   its other arguments solved the implicits. This is the shape of the
   existing test `examples/accept/cases-solved-unknown.sw` (SW-862):
   `okBool (MkBox 3) cases`, where the goal `Box ?a = Box Bool` was
   written before `MkBox 3` made `a` be `Nat`.
3. **Values a tactic keeps while it works:** atoms, facts, parts
   (SW-5622's case).

A value evaluated from a term on the spot (`cx.eval(t)`, `eval(g, env, t)`)
is filled in, and a read-back (`quote`) writes solutions in, so
"evaluate both, then compare" is safe.

This was found and fixed twice before, locally:

- SW-862: `Ctx::conv_now` (`crates/elab/src/check.rs:1127`): if `conv` says
  no and anything was solved in this declaration (`meta_trail` not empty),
  read both back, fill in (`interfaces::refresh`,
  `crates/elab/src/interfaces.rs:1460`), evaluate, compare again. 18 call
  sites use it. `by_hypothesis` (`cases.rs:1505-1528`) does the same by
  hand, refreshing the goal once.
- SW-5622: `omega::same_atom` (`omega.rs:2827`), the same idea with a
  shape test first so the loop over atoms stays cheap.
- `omega.rs:4609` and `4636`, `ring.rs:1280` retry a failed `unify` on a
  read-back for the same reason.

## 2. The call sites

`g` "live" means the evaluator can see this declaration's unknowns
(`cx.g()`); "none" means the code runs on finished terms.

### Safe (30)

| Site | Why | Confidence |
|---|---|---|
| `check.rs:1129`, `1137` | they are `conv_now` itself | high |
| `cases.rs:1510`, `1522` | `by_hypothesis`: second pass refreshes goal and hypotheses | high |
| `build.rs:97` | a "no" falls through to `unify`, which looks unknowns up | high |
| `reading.rs:1998` | a "no" falls through to `unify`, then undone (the comment names this very case) | high |
| `omega.rs:2845`, `2865` | `same_atom`, SW-5622's fix | high |
| `abstract_types.rs:733`, `check.rs:8106` | both sides read back, zonked, refused if any unknown is left, then evaluated | high |
| `interfaces.rs:705` | both sides evaluated on the spot | high |
| `rewrite/as_written.rs:810` | one term evaluated twice, on the spot | high |
| `assume.rs:512`, `time.rs:937` | level 0, finished statement against an admitted definition's type | high |
| `derive.rs:245`, `derive_induct.rs:2600`, `congruence.rs:552`, `shared.rs:178`, `partial.rs:763`, `818`, `819`, `lib.rs:3155`, `interfaces.rs:777`, `equations.rs:4681`, `equations/induct.rs:3591` | declaration-level passes over declared types, each side evaluated on the spot from a term | medium-high (I did not check each caller for a live store; the values are fresh either way) |
| `counterexample/inputs.rs:459` | closed generated inputs, level 0 | medium |
| `reading.rs:1051` | both sides computed from the same `prop` and `args`, so a stale unknown is on both | medium |
| `check.rs:5964` | compares environment entries, which are variables | medium |
| `crates/driver/src/live/term_diff.rs:426`, `436` | two finished bodies | high |

Also safe: the 18 `conv_now` calls (`cases.rs:1457`, `1490`, `2726`;
`check.rs:4801`; `lift.rs:417`; `facts.rs:959`;
`matching/as_written.rs:657`, `684`; `walk/two.rs:157`, `223`, `303`,
`304`, `307` twice; `walk/leaf.rs:65`; `walk/mod.rs:610`, `1183`, `2035`).

### At risk, wrong "no" only (35)

"Effect" is what the user would see. Likelihood is my estimate.

**Tactics searching the hypotheses (the ones that matter; 28 calls).** Each
compares a stored hypothesis type, or the goal as handed over, with raw
`conv`.

| Site | What it asks | Effect of a wrong "no" | Likelihood |
|---|---|---|---|
| `facts.rs:975` | `byFacts`: is a fact the goal? | fact in scope not used; `E-FACTS`, unless phase 2's `unify` finds it | high |
| `facts.rs:987` (two calls) | the same, equation flipped | as above | high |
| `facts.rs:1034` | is another fact the premise of a `P → Void` fact? | contradiction missed | medium |
| `facts.rs:413` | is this part already a fact? | duplicate fact, more search | low, harmless |
| `facts.rs:887` | is the goal one of its own ancestors? | loop not pruned; search runs to its attempt limit | low |
| `facts.rs:1523` | is this equation trivial? | a trivial equation tried as a substitution | low, harmless |
| `cases.rs:1562` | `cases`: is a part of a hypothesis the goal? | case not closed, `cases` fails | high |
| `cases.rs:2896`, `2731` | is a hypothesis the premise of an implication? | implication not applied | medium |
| `cases.rs:2264`, `2747`, `2750`, `2824`, `4036` | is this fact known already? | duplicate `let`s, or an `∨` split again; slower, same result | medium, mostly harmless |
| `cases.rs:1931` | `e = True` beside `e = False` for the same `e`? | contradiction missed | medium |
| `cases.rs:2238`, `2382` | are the two fields of `C a = C b` equal already? | a redundant `a = b` added | low, harmless |
| `cases.rs:3607` | is this value already split on? (large values only) | split repeated | low |
| `auto.rs:811` | is a side of a hypothesis's `&&` the goal's test? | goal `t = True` not closed | medium |
| `omega.rs:279` | does the premise compute to `a = a`? | falls into arithmetic proper; `facts.rs:959` asks the same with `conv_now` | low |
| `rewrite.rs:2920` | carried decisions: does the rewritten goal convert back? | `rewrite` fails | low (runs only after `unify` failed) |
| `rewrite.rs:1631` | does the replaced value equal `after`? | `None`; a display path as far as I read | low |
| `matching/as_written.rs:541` | fresh goal against the goal handed over | the slower path (`needs_goal`) | low |
| `data_auto.rs:202` | which parameters of two data types differ? | a non-`auto` parameter looks different: plain mismatch instead of the auto proof | low |
| `unify.rs:1565` | `?m + known` against `k + t`: is `known` `t`? | `?m` not solved here | low |
| `equations.rs:3038`, `6762` | does a pattern's Bool proof compute? (`cx.types[l]` of a saved context) | a narrower generated equation | low |

**Messages only (7 more calls).** A wrong "no" changes wording, never a result.

| Site | Effect |
|---|---|
| `check.rs:1522`, `goals.rs:469` | goal shown computed instead of as written |
| `check.rs:2732` | the `!=` note left out |
| `goals.rs:2342` | a lemma suggestion left out |
| `interfaces.rs:1304` | a "named alternative" hint left out |
| `reading.rs:199` | a test fact shown in its unread form |
| `dot.rs:289` | a noted type name not used for a method lookup (could turn into an unknown-method error; low) |
| `rewrite.rs:1631`, `matching/as_written.rs:541` | counted above; listed here as partly display |

(The table above holds 28 calls and this one 7 new ones: 35.)

**Reached inside the kernel crate, unknowns live (not in the 65).**

- The kernel's checker as a typing oracle: about 20 calls of
  `kernel::infer`, `check` and `check_type` from `cases.rs`, `rewrite.rs`,
  `matching.rs`, `check.rs`, `derive_decide.rs`, with a context built from
  the elaborator's. Its `cx.conv` (`crates/core/src/check.rs:197`, used at
  659, 707, 815, 899) can then say no on a stale type. Effect: the oracle
  refuses a term; the tactic gives up. Likelihood unknown; no per-site fix
  exists short of refreshing the whole context.
- Index unification for `match` (`crates/core/src/unify_index.rs:184`,
  `194`, called from `crates/elab/src/families.rs`). The sides' tops are
  forced (178-179), so a constructor clash is never invented; a stale
  unknown deeper in leaves a constraint "stuck": a spurious "can't decide
  this case" error. The kernel runs the same unification again on the
  finished term, so an impossible case is never accepted on the
  elaborator's word.
- `crates/core/src/pretty.rs:2858`: refuses terms with unknowns first;
  safe.

### With a soundness angle (0)

What I looked for: a "no" that lets something through without the kernel
re-making the judgement.

- A "no" that skips work (`cases.rs:2238`, `2382`, `facts.rs:1523`, the
  "known already?" tests) only adds redundant steps, each a kernel-checked
  term.
- The judgements the kernel doesn't repeat (`time.rs:937` derived time
  statement, `interfaces.rs:705` and `777` instance rules, `partial.rs`,
  `shared.rs`, `lib.rs:3155` clause shapes, `abstract_types.rs:733`) are
  all in the safe class, and all but `interfaces.rs:777` reject on "no".
  `777` reports an error on "yes" (the same parent asked for twice); its
  values come from a declared signature, evaluated on the spot.
- A wrong **"yes"** can't come from this: the same unknown with the same
  arguments is the same value whatever it is solved to.

## 3. The fix

### Option A (recommended): `conv` looks a solved unknown up

**The change.** At the start of `conv_step`, if either side is headed by an
unknown that has a solution, replace it (`force_solved`, `value.rs:1295`,
which fills unknowns and leaves glued calls folded) and carry on. About 15
lines in `crates/core/src/value.rs`, the same lines in
`crates/core/src/reference.rs:1413` if the reference evaluator is to stay
in step, and a paragraph in `docs/core.md`.

**What it should do.** Every site in section 2 gets the right answer for
cause A with no change of its own, including the oracle and index
unification, which no elaborator-side fix reaches.

**Cost and speed.**

- Kernel: values it checks have no `Head::Meta`, and its store answers
  "no solution" (`NoMetas`). The added test is one tag comparison on a
  neutral value per pair. If even that shows in the benchmark, it can move
  to the arms that are about to answer "different" (6249's guard failing,
  6327), which costs nothing on any "yes"; but then the number rules
  (`native::nat_like`, 6064) must be checked for a solved unknown that is
  a number. The lane measures and picks; I'd start at the top of the step.
- Elaborator: a lookup per unknown met, instead of two read-backs and two
  evaluations per "no" (what `conv_now` and `same_atom` pay today).
- The memos stay right: `CallMemo` lives for one outermost `conv`, during
  which nothing is solved; the tree memo is keyed by `meta_epoch` and
  already says a "different" is kept only while no solution can be made
  (`value.rs:7220-7234`).

**Trust.** `conv`'s doc says the kernel "never sees metavariables"
(`value.rs:5637`). That stays true of the kernel's own use: the new branch
can't run there. `force` and `same_closure_solved` (`value.rs:7834`) are
the precedent for elaborator-only behaviour in this file. It can only turn
a "no" into a "yes" where the two values are equal under the solutions
made; the elaborator's answers are advisory anyway.

**What it doesn't do.** Cause B where one side is a definition's stuck
`case` and the other isn't. `conv_now`'s refresh still covers that at its
18 sites.

### Option B: one entry point in the elaborator

Make every elaborator call go through `cx.conv_now` (or a `crate::conv`
that takes the `Ctx`).

- Covers causes A and B.
- Cost: a "no" with anything solved in the declaration pays two
  read-backs, two zonks and two evaluations. In the search loops
  (`facts.rs`, `cases.rs`) "no" is the usual answer, once per fact per
  goal part. `by_hypothesis` shows the mitigation (refresh the goal once,
  each hypothesis once); doing that properly means a cache of refreshed
  hypothesis types keyed by the trail's length: more code in about 25
  places, and a real slowdown risk in `byFacts` and `cases`, unmeasured.
- Doesn't reach the oracle or index unification.
- About a dozen of the 63 sites have no `Ctx` to hand (they take `g`); those are in
  the safe class, so they would stay as they are.

### Option C: refresh at the source

Refresh the goal and every hypothesis type when a tactic starts. Simple
to state, but pays for every hypothesis on every tactic call once
anything is solved, and values the tactic makes afterwards go stale again
(SW-5622's atoms were exactly that).

### Comparison

| | A: in `conv` | B: elaborator entry point | C: refresh at tactic start |
|---|---|---|---|
| Sites changed | 0 (one function) | about 35 | each tactic's entry |
| Cause A | all, plus oracle and index unification | elaborator sites only | goal and hypotheses only |
| Cause B | two stuck calls only (inferred) | all | at entry only |
| Cost on "yes" | one tag test | none | a refresh per hypothesis |
| Cost on "no" | a lookup per solved unknown met | two read-backs and evaluations | none after entry |
| Touches kernel crate | yes, inert for the kernel | no | no |
| New sites safe by default | yes | only if they remember the wrapper | no |

Lean 4 does A's equivalent in its elaborator's `whnf`/`isDefEq`, which
read an assigned metavariable's value as they go, with a separate kernel
that has none (from memory, not checked against its source for this note).
Stitchwort shares one `conv` between the two, which is why the change
lands in the kernel crate.

**Recommendation: A**, keeping `conv_now` as it is for cause B. Reason: it
is the only option that makes a new call site right without its author
knowing about this problem, which has now been found three times
(SW-862, SW-5622, this audit).

### What SW-5622's fix becomes

With A: `same_atom` is one budgeted `conv`; `same_shape`, the second
evaluation and the `resolved` cache go, as do the `Atom`s' kept terms if
nothing else reads them. `examples/accept/arithmetic-eta-atom.sw` is the
test that it still works. `recomputed` (`omega.rs:2871`, cause B) stays.
The `unify`-then-read-back retries at `omega.rs:4609`, `4636` and
`ring.rs:1280` are about `unify`, not `conv`, and stay.

Without A: leave `same_atom` as it is. `conv_now` would be wrong there: it
refreshes on every "no", and the atom loop answers "no" for nearly every
pair, which is what the shape test avoids.

## 4. Repro sketches

Not run (paper lane). All build on the SW-862 test's trick: an argument
that fixes `a` after the tactic's goal was written. The follow-up lane's
first job is to run each and note which fail on `main`; a tactic may get
there another way (`byFacts` phase 2 unifies), and a sketch may need its
syntax adjusted.

```
type Box (a: Type) = | MkBox (x: a)
def okBool [a: Type] (b: Box a) (h: Box a = Box Bool): Nat := 0

-- R1, facts.rs:975: the fact is the goal.
def r1 (h0: Box Nat = Box Bool): Nat := okBool (MkBox 3) byFacts

-- R2, facts.rs:987: the fact is the goal flipped.
def r2 (h0: Box Bool = Box Nat): Nat := okBool (MkBox 3) byFacts

-- R3, cases.rs:1562: the goal is a part of a hypothesis.
def r3 (h0: Box Nat = Box Bool ∧ 1 = 1): Nat := okBool (MkBox 3) cases

-- R4, cases.rs:2896 and 2731: a hypothesis is the premise of another, and
-- one of the two has a stale stored type. A lambda parameter with no
-- annotation gets its type as an unknown, solved by its first use.
def r4 (h0: Box Nat = Box Bool): List Nat :=
  [MkBox 3].map (b => (let imp: Box Nat = Box Bool → 1 = 1 := (p => byComputing); okBool b cases))

-- R5, auto.rs:811: a side of `&&` is the goal's test, the test's implicit
-- type argument stale.
def same [a: Type] (x: a) (y: a): Bool := True
def okTest [a: Type] (b: Box a) (x: a) (h: same x x = True): Nat := 0
def r5 (flag: Bool) (h0: (same 3 3 && flag) = True): Nat := okTest (MkBox 3) 3 cases

-- R6, facts.rs:1034: `P → Void` beside `P`, P stale in the goal's context.
def okNot [a: Type] (b: Box a) (h: ¬ (Box a = Box Bool) → 1 = 2): Nat := 0
```

R1 to R3 and R5 are the ones I expect to fail today (medium confidence);
R4 is the weakest sketch, and R6 is only a signature: both need a hypothesis whose *stored* type is stale, which wants a
lambda parameter with no annotation, for example
`[MkBox 3].map (b => okBool b byFacts)` with `h0` in scope. For the oracle
and index unification I have no sketch; if stage 1 lands they need none.

## 5. Question for Matt

**D3890: may the kernel crate's `conv` look up an unknown the elaborator
has solved, as `force` already does?** The problem: `byFacts`, `cases` and
`arithmetic` can miss a hypothesis that is in scope, because the check
they share with the kernel treats a filled-in blank as still blank; it has
been patched locally three times. The change: about 15 lines in
`crates/core/src/value.rs`, which run only when the elaborator is asking;
the kernel has no blanks, so its answers and its proofs are unchanged.
What it should do: all 35 at-risk sites answer correctly, with no slowdown
(estimated, to be measured in the lane). It is yours because it edits the
kernel's conversion function, a trust matter, even though the kernel's
behaviour doesn't change. [rec: yes, because the alternative is 35
per-site edits that slow the tactic searches and still leave the oracle
and `match` paths wrong, and the kernel-side risk is a branch it can't
reach.]

## 6. Calls I made

- Counted call expressions, not lines (`facts.rs:987` is two;
  `partial.rs:818-819` two).
- Tests inside `crates/elab/src/unify.rs` (5864 on) and
  `crates/driver/tests` are left out.
- `build.rs:97` and `reading.rs:1998` are "safe" because their fallback is
  `unify`, though the `conv` itself can answer wrongly.
- No D question on option B or C: if D3890 is "no", B at the high- and
  medium-likelihood sites only (about 12) is the fallback, an
  implementation call.

## 7. Not covered

- I did not trace each stale-value source to a failing program; section 1's
  sources are read from the code, and likelihoods are estimates.
- `unify` itself (it forces as it goes) and the row and effect code
  (`effects.rs` has its own `refresh`) were not audited.
- Whether two stuck `case`s are re-walked with solutions filled in
  (cause B) is inferred from `stuck_on_neutral`, not traced through
  `same_stuck_trees`.
- Syntactic comparisons of read-backs (`matching::same`) are a different
  mechanism; read-backs fill solutions in, so I left them.

## Tickets to file

In order.

1. **`conv` looks through solved unknowns** (needs D3890). Opus, 60 min.
   `conv_step` in `value.rs` (and `reference.rs` if the differential tests
   need it), `docs/core.md`, `conv`'s doc comment; simplify
   `omega::same_atom` as in section 3; turn R1 to R6 into
   `examples/accept/` files, each shown failing before the change where it
   does, with hash snapshots. Tests by name: the new examples,
   `arithmetic-eta-atom`, `cases-solved-unknown`, the `value.rs` unit test
   `a_solved_metavariable_is_the_same_as_its_solution_for_the_elaborator`
   and a new one beside it for `conv`, one differential test from
   `crates/driver/tests/proofs/differential.rs`. A performance-log entry
   from the benchmark is the verifier's or Overmind's, not the lane's.
   Proof terms can change where a tactic now succeeds earlier, so the
   hash snapshots for examples may move; the verifier runs those. The
   kernel-change rule (the lane and review run `examples::soundness`)
   needs Matt's agreement in the brief.
2. **Review of 1.** Fable (a kernel change), paper, 20 min. Checks the
   new branch can't run with `NoMetas`, the memo argument in section 3,
   and that no example's verdict changed from accept to reject.
3. **Cause B at the single-shot sites** (after 1; only if a repro is
   found). Sonnet, 40 min. `omega.rs:279`, `rewrite.rs:2920`,
   `matching/as_written.rs:541`, `data_auto.rs:202`, `dot.rs:289` to
   `conv_now`; a test per site that fails before. Tests by name: those,
   plus one existing example of each tactic touched.
4. **Tidy after 1.** DeepSeek, 20 min. `by_hypothesis`
   (`cases.rs:1505-1528`) becomes its first loop plus `conv_now`'s
   refresh only if `cases-solved-unknown` still needs it; the doc comment
   of `Ctx::conv_now` says it is for stuck computations (cause B) now.
   Tests by name: `cases-solved-unknown`, one `cases` example.

If D3890 is "no": instead of 1 and 2, one Sonnet lane (75 min) moving the
high- and medium-likelihood sites of section 2 (`facts.rs:975`, `987`,
`1034`; `cases.rs:1562`, `1931`, `2731`, `2896`; `auto.rs:811`) to the
`by_hypothesis` pattern, with R1 to R6 as tests, and a measurement of
`byFacts` and `cases` on two of the larger proofs by the verifier.
