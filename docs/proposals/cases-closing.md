# What `cases` should close: one rule for facts, splits and closers

**Status:** design note, 12 December 2026 (SW-6711, a Fable paper lane).
Nothing is built. The questions in [§7](#7-questions-for-matt) are Matt's.
Read against `main` at `775eb63b6`, with the release binary built at 17:24
that day (after SW-6694's `Decidable.iff`).

How claims are marked:

- **[probe]**: checked today with that binary on a scratch file. Five
  files, 36 theorems; each is quoted where it is used.
- **[read]**: read today in the file named: Stitchwort's
  `crates/elab/src/cases.rs` and `auto.rs`, or Lean 4.34.1's installed
  source (`nixpkgs#lean4`).
- **[source]**: from the linked page, fetched today through a summarising
  fetch, so quotations are as the fetch returned them; the Isabelle
  tutorial was read as extracted text.
- **[inference]**: my own conclusion.

## In plain words

**The problem.** This week's day 9 proofs kept hitting the same wall from
different sides. `cases` proves a small fact when the fact is written one
way and fails when it is written another: named or bound by a pattern,
alone or inside an "and", as a hypothesis or as the goal's negation. Each
failure was filed as its own ticket (SW-6695, SW-6696, SW-6708). They are
one gap: `cases` has a good list of ways to close a case, but each way
looks at the hypotheses through its own narrow window.

**The change.** One rule, in three steps, replacing the windows:

1. **Open the facts.** Every hypothesis is a fact, wherever it sits: an
   "and" gives its parts, a "there is" gives its witness and fact, a
   definition that computes to one of these is read as it. No branching,
   no cost in cases.
2. **Split, in a fixed order.** An "or" fact; then what the goal waits
   for; then what a fact waits for; then the fallback. Today the third is
   missing for most facts.
3. **Close.** The closers of today, each now looking at every opened
   fact, plus one new one: a fact with no variables that its decision
   procedure says is false.

What `cases` refuses stays a short fixed list: it uses no lemma, guesses
no witness, unfolds nothing that doesn't compute, does no induction and
chains no implications.

**What it should do.** Of the 11 probe theorems that fail today, 8 pass
under this rule [inference, by walking each through the rule in §4.6],
and `cases shape, connects` passes with stage 5. The other two are a
named `cases shape` that stops by design, where bare `cases` now does
the job. Day 9's
`otherEndOfConnects`, `twoEnds` and `oppositeDiffers` each become a bare
`cases` [inference]. The existing budgets (64 cases, 256 in the second
try, 20 million steps) are unchanged, and no closer is added that
searches.

## 1. The gaps, as one family

The tickets, the probes behind them, and what the code does. `Dir` has
four constructors, `Shape` six; `Connects shape d` is day 9's spec
definition, a `match` on `shape` giving an `∨` of two equations on `d`
(`aoc/src/Aoc/Year2026/Day09/Spec/Spec.sw`).

| # | Gap | Today [probe] | Cause [read] |
|---|---|---|---|
| A | **A fact inside an `∧` isn't split or refuted.** `held: (Up = Up ∨ Up = Down) ∧ (Right = Up ∨ Right = Down)` with goal `Void` (SW-6696) | `E-CASES`, "found nothing to split on". Written `match held with \| (onFrom, onTo) => cases`, or after `let (_, second) := held`, it passes. `held: (Up = Up ∨ Up = Down) ∧ Right = Up` with goal `n = 5` fails too, though `Right = Up` alone is refuted at once | `or_hypothesis` looks only at a hypothesis whose own type is `∨`; `by_contradiction` only at a hypothesis whose own type is an equation of constructors. The parts of a conjunction (`auto::hypothesis_parts`) are read only by the "a hypothesis proves the goal" closer |
| B | **The same fact is decided as a goal and not as a hypothesis.** `¬((Up = Up ∨ Up = Down) ∧ (Right = Up ∨ Right = Down))` | `cases` and `byDecision` both prove it. As the hypothesis `held` of A, `cases` fails | The decision closer runs on the goal only |
| C | **What a fact waits for isn't split.** `connects: Connects shape d`, `none: shape.otherEnd d = None`, goal `Void` (SW-6708), with day 9's own definitions | `E-CASES` after 12 cases, 4 open: it split `d` and two internal equality tests, never `shape`, so `connects` stayed `Connects shape Up`. Day 9's `twoEnds` (three `Connects shape …` facts, goal an `∨` of equations) fails after 64 cases: the fallback splits `direction`, `other`, `one` and never `shape`. With a toy `otherEnd` written as a `match` on `shape`, it passes: the `None` fact is then stuck on `shape` itself | `stuck_sides`: `cases` follows a hypothesis only when it is an equation between a constructor and a stuck term. A hypothesis whose type is a stuck proposition is never searched. The fallback takes only variables the goal mentions |
| D | **A negated goal stuck on a variable.** `d.opposite ≠ d` (SW-6708) | `E-CASES`: after introducing `d.opposite = d` the goal is `Void`, with nothing to split. `cases d` passes | The same rule as C: the equation has no constructor side, so it isn't followed; the goal `Void` mentions no variable, so there is no fallback |
| E | **A fact under `∃`.** `held: ∃ (d: Dir) => d = Up ∧ d = Down`, goal `n = 5` | `E-CASES`, "found nothing to split on" | No step opens an `∃` |
| F | **A named split can't name a fact that becomes an `∨` after an earlier split.** `cases shape, connects` | `E-CASES`: "`connects` can't be split: its type `Connects shape d` isn't data, an `∨` or a `Bool`". `cases shape` alone leaves `connects: d = Up ∨ d = Down` unsplit (D3709: a named `cases` splits nothing else) | `named_kind` classifies every target before any split |
| G | **An `↔` goal over facts that aren't decidable.** Before SW-6694, day 9 wrote `{ forward = held => cases, backward = held => cases }` four times (commit `e706e5f84` removed them) | With decidable sides, bare `cases` now passes (SW-6694). 6 such lines remain in `aoc/src`, e.g. `{ forward = fewer => cases then arithmetic, backward = onBorder => cases then arithmetic }` (`Year2026/Day06/Proofs/Walk.sw:28`) | `by_parts` builds a record of proofs only from parts that close without a split; an `↔` whose directions each need `cases` is left to the user |
| H | **The split path shows internals.** | In C's error: "the splits arrivedFrom = Up, `Std.Nat.equal 0 (Dir.%tag shape.ends.one) = False`, …" for the test the source writes `arrivedFrom == ends.one` | The path prints the atom as computed |

**SW-6695 (a hypothesis bound as `_` is ignored) did not reproduce**
[probe]. Five shapes passed with `_`: a top-level `_ => cases`; two `_`
hypotheses where the first is the one needed; `{ forward = _ => cases,
backward = _ => cases }` under `match s with | _ =>`; the same in a
catch-all arm after a split; and day 9's `connectsMeans` exactly as first
written, under its six-way or-pattern. Either SW-6694 fixed the case, or
it needs a shape I didn't find. Stage 0 asks the AoC session for the
failing text before anyone works on it. The rule below covers it either
way: a fact doesn't need a name.

SW-6707 (`f.induct` for a definition whose body starts `let x <- …`) is a
different family: it is about which induction principle is generated, not
about what closes a case. It stays its own ticket, next to
[function-induct-scrutinee.md](function-induct-scrutinee.md); §5 lists
it only for order.

**How often the hand forms appear** [measured by `grep` today]:

| Form | `aoc/src` | `tools/fmt` | std |
|---|---|---|---|
| `.impossible` (all uses) | 612 | 577 | 767 |
| `falseNotTrue (Eq.trans …)` / `trueNotFalse (Eq.trans …)`: two facts about one test | 52 | 23 | 72 |
| `noneNotSome`, `someNotNone`, `zeroNotSucc`, `succNotZero` by name | 97 | 15 | 188 |
| `rewrite … at h then cases` | 11 | 22 | 1 |
| `\| Inl x \| Inr x =>` arms | 7 | 7 | 9 |
| `forward = x => cases …` | 6 | 0 | 0 |

These are ceilings, not predictions. Most `.impossible` lines feed a fact
through a lemma call, which `cases` will still not do, and earlier
predictions of this kind came in well below their sketches (`byFacts`,
the walk). The honest claim is narrower: the proofs lanes wrote this week
as `cases x then match h with | Inl … | Inr … => rewrite … at … then
cases` become `cases`.

## 2. What the others do

### 2.1 Lean 4

- **`contradiction`** closes a goal whose hypotheses are "trivially
  contradictory": an empty inductive type, `none = some true`, a
  "Decidable false proposition" (`h : 2 + 2 = 3`), `h : p` beside
  `h' : ¬ p`, and `x ≠ x` [read: `Init/Tactics.lean:185-208`]. It looks at
  each hypothesis as written: no splitting, no opening of `∧`
  [inference from the list].
- **`decide`** evaluates the goal's `Decidable` instance. "The target is
  not allowed to contain local variables or metavariables"; `decide
  +revert` first moves the relevant hypotheses into the goal. A false
  goal is reported as false: "tactic 'decide' proved that the proposition
  … is false" [read: `Init/Tactics.lean:1408-1472`].
- **`cases` / `rcases` / `obtain`**: `cases x` splits one value and
  "detects unreachable cases and closes them automatically" [read:
  `Init/Tactics.lean:1022-1045`]. `rcases` "will perform `cases`
  recursively, according to a pattern": `⟨p1, p2⟩` for "nested
  conjunctions or existentials", `p1 | p2` for "a nested disjunction",
  and `rfl`, which "calls `subst` on the hypothesis" [read:
  `Init/RCases.lean`, module doc]. The user writes the shape; nothing is
  chosen for them.
- **`split`** breaks "nested if-then-else and `match` expressions into
  separate cases", in the goal or `at h`, one layer per call [read:
  `Init/Tactics.lean:1192-1205`].
- **`omega`** opens the logic of its facts itself: `And` gives both
  parts, `Iff` a disjunction of two conjunctions, `Not` is pushed
  inwards, and an `Or` is kept aside and split only "if the problem is
  not otherwise solvable" [read: `Lean/Elab/Tactic/Omega/Frontend.lean:
  487-507, 620-646`; the quotation is the docstring at
  `Init/Tactics.lean:1516`].
- **`simp_all`** simplifies "the hypotheses and target … multiple times
  until no simplification is applicable" [read: `Init/Tactics.lean:
  687-691`]; it rewrites with the library's default set.
- **`aesop`** has three rule kinds. "Normalisation rules … must generate
  zero or one subgoal" and run "in a fixpoint loop"; safe rules "should
  be provability-preserving" and are applied without backtracking;
  unsafe rules "are tried only if all available safe rules have failed"
  [source: [README](https://github.com/leanprover-community/aesop/blob/master/README.md)].
  Built in: `And` is split safely, a hypothesis `Or` is cased safely
  (`safe 100 cases`) while proving an `Or` goal by a side is unsafe
  (`50% constructors`), `Iff` is split safely, and choosing an `∃`
  witness is unsafe (`30%`) [source:
  [`Aesop/BuiltinRules.lean`](https://github.com/leanprover-community/aesop/blob/master/Aesop/BuiltinRules.lean)].
  Unfolding is opt-in for each definition (`@[aesop norm unfold]`)
  [source: README]. Limits: 30 rule applications deep, 200 in all, 100
  normalisation steps a goal [source:
  [`Aesop/Options/Public.lean`](https://github.com/leanprover-community/aesop/blob/master/Aesop/Options/Public.lean)].
- **`grind`** limits itself to 9 case splits a branch; it splits `match`
  and `if` by default, and an inductive predicate only when its type is
  marked [read: `Init/Grind/Config.lean:29-56`].

### 2.2 Isabelle

From *Programming and Proving in Isabelle/HOL*
[source: [prog-prove.pdf](https://isabelle.in.tum.de/doc/prog-prove.pdf), §2.5.4-2.5.6, §3.3, §3.4]:

- **`simp`** "simplifies the assumptions P i and the conclusion C" with
  the rule set, the lemmas named, "and the assumptions". Definitions are
  not expanded: "by default they are not: the simplifier does not expand
  them automatically … This style makes proofs more robust".
- **Splitting.** "Goals containing if-expressions are automatically
  split into two cases by simp"; "Case expressions are not split
  automatically by simp, but simp can be instructed to do so" (`split:
  nat.split`); "Splitting if or case-expressions in the assumptions
  requires split: if_splits".
- **`auto`**: "In some cases, auto is overeager and modifies the proof
  state too much. In such cases the more predictable simp method should
  be used." `simp` and `auto` "show you where they got stuck" and
  "perform the obvious steps but are highly incomplete".
- **`blast`** "is (in principle) a complete proof procedure for
  first-order formulas … In practice there is a search bound", "does no
  rewriting and knows very little about equality", and "either succeeds
  or fails". When it fails, "you have no clue why".

### 2.3 Rocq

- **`destruct`** replaces the term by each constructor in the goal and
  the hypotheses selected; the equation is kept only with `eqn:`
  [source: [reasoning-inductives](https://rocq-prover.org/doc/V9.1.0/refman/proofs/writing-proofs/reasoning-inductives.html)].
- **`inversion`** "introduces a goal for each constructor of the
  proposition that isn't self-contradictory" and generates "equalities
  between expressions that appeared in the hypothesis". **`discriminate`**
  with no argument "does an intro for each premise in the goal, then it
  checks all the resulting hypotheses for impossible equalities"
  [source: the same page].
- **`tauto`** "implements a decision procedure for intuitionistic
  propositional calculus"; it "unfolds negations and logical equivalence
  but does not unfold any other definition". **`intuition`** uses the
  same search "to generate a set of subgoals equivalent to the original
  one" and runs a solver on them; "tauto is simply intuition fail"
  [source: [logic](https://rocq-prover.org/doc/V9.1.0/refman/proofs/automatic-tactics/logic.html)].
- **`lia`** is "a decision procedure for linear integer arithmetic";
  its formulas include `∧`, `∨`, `↔`, `→` and `¬`, and "are normalized
  into conjunctive normal form" [source:
  [micromega](https://rocq-prover.org/doc/V9.1.0/refman/addendum/micromega.html)].
- `auto`, `easy` and `congruence` are covered in
  [closer.md §3](closer.md#3-prior-art-from-the-sources).

### 2.4 Each gap, in each system

| Gap | Lean | Isabelle | Rocq |
|---|---|---|---|
| A: a fact inside `∧` | `rcases h with ⟨a, b⟩` by hand; `omega`, `simp_all` and `aesop` open it themselves | `auto` and `blast` open it (safe elimination) [inference from §3.3] | `destruct h as [a b]` by hand; `tauto`, `intuition`, `lia` open it |
| B: a closed false hypothesis | `contradiction` (decidable false proposition); `decide +revert` | `simp` rewrites it to `False` | `discriminate` for constructor equations; `tauto` for logic |
| C: a fact stuck on a value, behind a definition | not automatic: `cases shape <;> simp_all [Connects]`, naming the definition | not automatic: `cases shape; auto simp: Connects_def` | not automatic: `destruct shape; simpl in *; intuition` |
| D: `f d ≠ d` | `cases d <;> decide`, or `decide +revert` | `cases d; simp` | `destruct d; discriminate` |
| E: a fact under `∃` | `obtain ⟨d, h⟩ := held`; `aesop` and `simp_all` open it | `auto`, `blast` | `destruct held as [d h]`; `firstorder` |
| F: naming the fact to split | `rcases` patterns | `elim` / `cases` rules | intro patterns |
| G: `↔` from two directions | `constructor <;> …`; `aesop` splits it safely | `auto` (via `iffI`) | `split; …`; `tauto` unfolds it |

The row for C is the one that matters [inference]. No system splits a
variable because a hypothesis hides it behind a definition, unless the
user names the variable or the definition. Each of them makes the user
name the definition because unfolding is by choice there. In Stitchwort
computing is free and universal (`byComputing`, and every closer, sees
through any definition that computes), so the definition needs no name;
what is missing is only the split, and the split is of a finite type.
That is why C can be automatic here and stay predictable.

**What the three agree on** [inference]:

1. Opening a hypothesis (`∧`, `∃`) is safe, cheap and never needs a
   bound; every automatic tool does it without being asked. Aesop makes
   it a class: steps that make at most one goal run to a fixpoint first.
2. Splitting is where cost and surprise come from, so it is either named
   by the user (`rcases`, `destruct`, `split:`) or bounded and last
   (`omega`'s disjunctions "if … not otherwise solvable", `grind`'s 9).
3. Choosing a side of an `∨` goal or an `∃` witness is a guess; only
   search tools do it, marked unsafe.
4. The tools that explain their failures (`simp`, `auto`: "show you
   where they got stuck") are the ones the tutorials recommend first;
   the complete ones (`blast`) leave "no clue why".

Stitchwort's `cases` already follows 2 and 4. It does 1 only for one
closer, and that is the gap.

## 3. What Stitchwort has [read]

`cases` at each case tries, in order (`cases.rs`, head comment and
`node`): computing; a contradiction (an equation of different
constructors, or `e = True` beside `e = False`); taking a constructor
equation apart; a hypothesis of the goal's type, or a part of one; `t`;
a conjunction of parts that close without a split; substitution by an
equation with a variable side; an implication whose premise holds. Then
it splits: an `∨` hypothesis (first try), what the goal is stuck on, what
a constructor-equation hypothesis is stuck on. Then, only in a case
otherwise open: `arithmetic`, the goal's decision, introducing binders,
an implication applied to a part, the last resort, the fallback. A
failed `cases` tries once more with hypotheses first and 256 cases.

Three things shape the gaps:

- A hypothesis counts only if its name resolves to it (`visible`), which
  is also how stale copies from earlier splits are skipped.
- "Parts" of hypotheses (sides of `∧`, what a test fact reads as, up to
  depth 8 and 64 readings: `auto.rs`, `MAX_PART_DEPTH`, `MAX_READS`) are
  computed by `auto::hypothesis_parts`, and read by one closer.
- `auto` (for `[auto h: P]` arguments) and `byDecision` never split:
  `auto` takes a hypothesis, a decision, a part of a fact, or a
  contradiction; `byDecision` runs the goal's `Decidable` instance.

## 4. The design

### 4.1 The rule

At each case, `cases` does three things in this order.

**Step 1: open the facts.** No branching; nothing here uses the case
budget.

- Every hypothesis in scope is a fact, whether or not it has a name.
  (A stale copy left by an earlier split is skipped by a mark on the
  copy, not by looking its name up.)
- A fact `A ∧ B`, a record of proofs, or a test fact that reads as a
  conjunction (`(a && b) = True`) gives its parts as facts. This is
  today's `hypothesis_parts`, with its bounds, made visible to every
  step below instead of one.
- A fact `∃ x => P x`, when the goal is a proposition, gives a witness
  and the fact `P x`. The witness is shown with a hygienic name (`d✝`),
  as constructor fields are today.
- A fact whose type computes, in this case, to one of these forms is
  read as that form. This is what `force` already does and is why the
  toy version of C passes; no definition is unfolded by choice, and an
  opaque definition stays closed.
- An equation of the same constructor gives its fields' equations; one
  with a variable side replaces the variable (both as today).

**Step 2: split, in this order.** Each split costs cases.

1. A fact `A ∨ B`, neither side already known (today's rule, now also
   for an `∨` that step 1 opened out of an `∧` or an `∃`).
2. What the goal is stuck on (today's atoms).
3. What a fact is stuck on. Today: a fact `stuck = Constructor`. New: a
   fact whose own type is stuck (`Connects shape d`, waiting for
   `shape`), and an equation stuck on both sides (`d.opposite = d`). The
   value split is the innermost one of a splittable type, as for the
   goal: finite, not recursive, not a proposition.
4. The last resort and the fallback, as today.

**Step 3: close.** Before each split and in each new case, the closers
of today in today's order, each reading all opened facts. One is new:

- **A fact with no variables that its decision procedure says is
  false** closes the case, as Lean's `contradiction` does for a
  "Decidable false proposition". It is tried once for each such fact,
  after the constructor-equation contradiction and before any split.

On the goal's side, two additions, each only in a case otherwise open:

- A goal `A ↔ B` is proved as its two directions, each this same
  `cases` under its introduced hypothesis, sharing one budget:
  `{ forward = cases, backward = cases }`.
- A goal `A ∨ B` takes a side that a closer of step 3 proves without
  splitting; left first. Nothing is searched: two attempts.

### 4.2 What it never does

The list is part of the design; each item is something another system's
closer does and `cases` will not.

| Never | Instead |
|---|---|
| use a lemma it wasn't given | `cases then byFacts [lemma]`, `cases then t` |
| choose a witness for an `∃` goal | `(witness, cases)` |
| unfold a definition that doesn't compute (opaque, or stuck on a list or number) | `rewrite f.unfold at h then cases`, or split the value first |
| induction; splitting a recursive value more than once | recursion in the theorem, `match induct` |
| chain implications, or apply a local `∀` | `byFacts` |
| rewrite with an equation that has no variable side | `rewrite h then cases` |
| split anything in a named `cases x, y` beyond what is named and its fields (D3709) | name it |

### 4.3 The named form

`cases x, y then t` keeps D3709: the proof chooses the splits. Two
changes:

- Step 1 (opening) and step 3 (closing, with the new closer) apply in
  each case, since neither branches.
- A target is classified when its turn comes, not before the first
  split. `cases shape, connects` then reads as it should: split `shape`;
  in each case `connects` has become an `∨`, so split that. A target
  that still isn't data or an `∨` at its turn gets today's error, with
  the type it has in that case.

### 4.4 `byDecision` and `auto`

No change to what they do, and one shared piece of code.

- **`byDecision`** stays "run the goal's decision procedure": no
  hypotheses, no splits. A goal with variables of finite types is
  `cases`' work; its error should say so.
- **`auto`** (`[auto h: P]`) stays non-splitting, because it runs
  unseen at call sites and must be fast. It gets step 1 and the
  non-splitting part of step 3 by calling the same function `cases`
  does, so the two can't drift: today they share `by_contradiction` and
  the parts, and differ in which hypotheses they look at (`auto` looks
  at every level, `cases` at named ones; my reading of why SW-6695-like
  reports come and go).
- `rewrite repeatedly`'s closing step (`close_by_hypotheses`) is the
  same function again.

So there is one definition of "the facts in scope" and one of "closes
without splitting", used by four tools. `cases` adds splitting; nothing
else does.

### 4.5 Limits and cost

- **Opening** is bounded by the existing part bounds (depth 8, 64
  readings); an `∃` is opened at most 8 times in a case [inference: the
  number is a first guess, to be set by the stage's tests].
- **Splits** share today's budgets: 64 cases, 256 in the second try, 20
  million evaluation steps. No new budget.
- **The decided-false closer** runs only on facts with no variables,
  once for each in a run, inside the step budget.
- **Order protects existing proofs** where it can: the new closer runs
  where a case would go on to split; the `↔` and `∨` goal steps run only
  in a case otherwise open. The exception is step 2.3, below.

**Step 2.3 before the fallback.** `twoEnds` needs it there: the fallback
is what spends its 64 cases on the wrong variables. So a proof that
today closes by the fallback, in a case that also has a stuck
proposition among its facts, will split differently: a different term
and hash, and possibly a different count of cases. The end state is
better (the split is aimed by a fact instead of taken by constructor
count), but which existing proofs change can't be told on paper. Stage 2
measures it.

**Expected cost on the motivating proofs** [inference, counted by hand;
to be measured]:

| Proof | Today | Under the rule |
|---|---|---|
| A: `held: (… ∨ …) ∧ (Right = Up ∨ Right = Down)` | fails | 0 splits: `held` has no variables and decides false |
| `otherEndOfConnects` (C) | fails after 12 cases | about 36 cases if `shape` is split where the case is otherwise open; 18 if a stuck proposition is split before an equation's tests. Stage 2 picks by measuring |
| `twoEnds` (C) | fails after 64 cases | 6 shapes, then three `∨` facts each: up to about 84 nodes, so it may need the second try's 256. Day 9's own `cases shape then cases` passes today with a budget for each shape |
| `oppositeDiffers` (D) | fails | 4 cases |

### 4.6 The probes under the rule

Each failing probe, walked through §4.1 [inference]:

| Probe | Closes by |
|---|---|
| `held: (Up = Up ∨ Up = Down) ∧ (Right = Up ∨ Right = Down) ⊢ Void` | decided false |
| `held: (Up = Up ∨ Up = Down) ∧ Right = Up ⊢ n = 5` | opened; `Right = Up` is a constructor clash |
| `held: d = Up ∧ (d = Down ∨ d = Left) ⊢ Void` | opened; `d` replaced by `Up`; the `∨` split; two clashes |
| `connects: Connects shape d`, `none: shape.otherEnd d = None ⊢ Void` | step 2.3 splits `shape`; the `∨` splits; `none` computes to a clash |
| `twoEnds` | step 2.3, then three `∨` splits, `different` applied, the goal decided |
| `⊢ d.opposite ≠ d` | introduced; step 2.3 splits `d`; four clashes |
| `held: ∃ (d: Dir) => d = Up ∧ d = Down ⊢ n = 5` | opened twice; `d✝` replaced; clash |
| `h: ∃ (e: Dir) => d = e ∧ e = Up ⊢ (d == Up) = True` | opened; substitution; computing |
| `cases shape` on C's two theorems | no: a named `cases` doesn't split the `∨`; write `cases shape, connects` (stage 5) or bare `cases` |
| `cases shape, connects` | stage 5 |

### 4.7 Messages

`E-CASES` already shows the path, the hypotheses, the goal, and often a
counterexample. Four changes:

1. **The path in the source's words.** A split test is shown as written,
   `(arrivedFrom == shape.ends.one) = False`, never
   `Std.Nat.equal 0 (Dir.%tag shape.ends.one) = False`.
2. **A fact `cases` couldn't use says why**, one note for each, from the
   list in §4.2:
   "`sorted: Sorted xs` waits for `xs`, a list, which `cases` doesn't
   split: `match xs with …`, or `rewrite Sorted.unfold at sorted`";
   "`step: ∀ (n: Nat) => …` is a rule `cases` doesn't apply: `cases then
   byFacts`".
3. **An `∃` goal says what to write**: "the goal is an `∃`: give its
   witness, `(w, cases)`".
4. **Opened facts are shown as opened**, with where they came from:
   "`held.right`: Right = Up ∨ Right = Down", and a witness as `d✝ (from
   held)`.

No new error code. `E-CASES-BUDGET` is unchanged.

## 5. Stages

Each is its own ticket and lane; none needs another's code except where
said. Estimates are agent minutes, from like lanes' actuals: SW-6694
(`Decidable.iff`, Opus) 7 min; SW-5506 (impossible cases, Opus) 15;
SW-5493 (Opus) 25; SW-6423 (`byFacts` constructor equation, Sonnet) 11;
SW-2000 and SW-2975 (`cases` fixes, Sonnet) worked first time. `cases` is
a tactic, so D2506 puts its behaviour changes on Opus; messages and docs
are Sonnet's.

| Stage | What | Model | Estimate | Tests it adds |
|---|---|---|---|---|
| 0 | SW-6695: ask the AoC session for the failing text; reproduce it; if it fails, fix with a test; if not, close it citing the five shapes that pass | Sonnet | 15 min | the repro, as `examples/accept/cases-unnamed-hypothesis.sw` |
| 1 | **Facts inside `∧`** (SW-6696): the contradiction closer, the `∨` split and the stuck-fact search read the parts of hypotheses. Staleness by a mark, not a name | Opus | 25 min | gap A's three probes |
| 2 | **What a fact waits for** (SW-6708): stuck propositions and equations stuck on both sides as split sources, before the fallback. Measure cases and milliseconds on C and D's probes in both orders of §4.5 and keep the cheaper; report every existing example whose hash changes | Opus | 35 min | C and D's probes; day 9's three lemmas as bare `cases` in an example |
| 3 | **A closed fact decided false** closes the case | Opus | 20 min | gap B's probe; a reject example where the fact has a variable |
| 4 | **`∃` facts opened** | Opus | 25 min | gap E's two probes |
| 5 | **Named targets classified in turn** (`cases shape, connects`); opening and closing in named cases | Sonnet | 20 min | gap F's probe; today's error kept for a target never splittable |
| 6 | **`↔` and `∨` goals**: an `↔` as two directions; an `∨` by a side that closes without a split | Opus | 25 min | day 6's `Walk.sw:28` shape; an `∨` goal from a part of a fact |
| 7 | **Messages** (§4.7) | Sonnet | 25 min | reject examples for each note |
| 8 | **One closing function** for `cases`, `auto` and `rewrite repeatedly` (§4.4): a refactor with hashes unchanged | Opus | 30 min | none new; the existing `cases-*`, `decide/` and `auto` examples must keep their hashes |
| 9 | **Docs and a pilot**: the proving guide's `cases` entry, guide chapter 10 and `docs/syntax.md` rewritten around the three steps and the never-list (shorter than today's entry); then day 9's `Loop.sw` and one formatter file converted by hand, lines before and after reported | Sonnet | 40 min | the guide's snippets |

Order: 0 any time. 1, 2 and 3 first, in that order, since they close the
filed tickets (SW-6696 and SW-6708 become stages 1 and 2; SW-6695 is
stage 0). 4 to 7 in any order. 8 after 1 to 4, so it moves the final
shape once. 9 last. About 4.5 agent hours in all.

SW-6707 (`f.induct` for a body starting `let x <- …`) is not in this
table: it is functional induction's, an Opus lane of its own.

Each behaviour stage re-records the hash snapshots it moves and says
which, and the verifier after stages 1, 2 and 8 should include a whole
`tools/fmt` check without the cache, since those change the route
existing proofs take.

**Bar for the pilot (stage 9).** Predicted: `Loop.sw`'s three `cases x
then match … then cases` proofs become `cases` or `cases x, h`, and the
formatter file loses under 5% of its proof lines. If the pilot finds
less, say so and stop; no sweep follows without a measured pilot (the
`byFacts` and walk sketches overpredicted).

## 6. Risks

- **Speed.** `cases` is already 4 to 25 times slower than a hand term on
  small goals (closer.md, measured). Step 1 adds work at every node:
  reading parts for the contradiction closer and the `∨` search, where
  today only one closer reads them. Mitigation: compute the parts once
  for each node and share them (today `Parts::of` is built per closer);
  stage 1 reports milliseconds on `examples/accept/cases-*.sw` before
  and after, and stops if the median rises by more than a tenth.
- **Proofs that change.** Step 2.3 before the fallback changes the
  splits, terms and hashes of some proofs that pass today, and could
  push one over 64 cases into the second try, or over 256 into failure.
  It can't be counted on paper. Stage 2 reports every changed hash in
  the examples; the whole-project effect shows in Overmind's rolling
  check, and a proof that fails gets `cases x` naming its split.
- **Surprise from opening `∃`.** A witness appears in messages under a
  name the user didn't write. It is never split unless something is
  stuck on it, and messages say where it came from (§4.7).
- **Surprise from step 2.3.** A fact about a 60-constructor token kind
  could aim a 60-way split where today `cases` stopped at once with
  "nothing to split on". The budget bounds it, and the error names the
  split; but a quick failure becomes a slower one. The `∨`-first rule
  already guards the common case (a fact `kind = Minus ∨ kind = Bang`).
- **The decided-false closer hides a false hypothesis.** A theorem whose
  hypothesis is closed and false is vacuous; `cases` would prove it
  silently. That is true today of a constructor clash too. A lint for a
  theorem hypothesis that decides false would catch both; filed as a
  finding, not part of this design.
- **More ways to succeed means less obvious why.** The hover on `cases`
  already lists how each case closed (goal-at-any-point, stage 5); the
  new closers need their own words there ("by a false fact", "by the
  left side").
- **Stage 8's refactor** touches `auto`, which every `[auto]` argument
  in the repo goes through. It must be hash-neutral, and is the one
  stage whose review should be Fable's or a second Opus read.

## 7. Questions for Matt

Numbered by the orchestrator from the highest D in use (D4066 is the
highest in this week's worklog).

1. **Adopt the three-step rule as what `cases` is** (open facts wherever
   they sit; split in a fixed order; close), with the never-list of §4.2
   as its stated limits? It is user-visible language: the guide would
   teach `cases` this way. *Recommend: yes.*
2. **Let bare `cases` split what a fact waits for, before the fallback**
   (§4.1 step 2.3)? It is what makes day 9's lemmas one word, and the
   one change that alters proofs that pass today (terms, hashes,
   possibly a budget). The alternative is to do it only where the case
   would otherwise be open, which leaves `twoEnds` needing `cases
   shape`. *Recommend: yes, with stage 2's report of what changed.*
3. **Should `cases` prove an `↔` goal as two directions, and an `∨` goal
   by a side that closes without a split** (stage 6)? The first replaces
   `{ forward = h => cases, backward = h => cases }`. The second is the
   only place the design picks between alternatives, though without
   search. *Recommend: yes to `↔`; yes to `∨`, limited to two attempts
   with no split.*
4. **Keep `cases` from ever using a lemma, guessing a witness or
   unfolding what doesn't compute**, leaving those to `cases then
   byFacts [lemma]` and explicit terms? This is the line between
   `cases` and a search tool like `aesop` or `auto`. *Recommend: yes,
   keep the line. Predictable failure messages depend on it.*

The orchestrator's calls, not questions [my view]: the order of stages;
the `∃` bound; whether stage 2 splits a stuck proposition before or
after an equation's tests (by measurement); keeping D3709 for the named
form.

## 8. Findings worth tickets

- SW-6695 doesn't reproduce on today's binary in five shapes (§1).
- `E-CASES`'s split path prints `Std.Nat.equal 0 (Dir.%tag …)` for a
  derived `==` (stage 7 covers it, but it is a bug in its own right).
- `cases shape, connects` is refused before any split though `connects`
  becomes an `∨` in every case (stage 5).
- A theorem hypothesis with no variables that decides false, or equates
  different constructors, makes the theorem vacuous without a word: a
  lint candidate.
- `byDecision`'s error on a goal whose variables are all of finite types
  could point at `cases` (not probed).
- The proving guide's `cases` entry is one 40-line paragraph of special
  rules in the order they were built; stage 9 rewrites it, but it could
  be restructured today without any code change.

## Sources

- Lean 4.34.1, `src/lean` under the Nix store path of `nixpkgs#lean4`:
  `Init/Tactics.lean` (185-208 `contradiction`, 687-692 `simp_all`,
  1022-1046 `cases`, 1192-1205 `split`, 1397-1472 `decide`, 1498-1529
  `omega`), `Init/RCases.lean` (module doc), `Init/Grind/Config.lean`
  (29-75), `Lean/Elab/Tactic/Omega/Frontend.lean` (372-507, 617-658).
- Aesop, fetched 12 Dec 2026:
  <https://github.com/leanprover-community/aesop/blob/master/README.md>,
  <https://github.com/leanprover-community/aesop/blob/master/Aesop/BuiltinRules.lean>,
  <https://github.com/leanprover-community/aesop/blob/master/Aesop/Options/Public.lean>.
- T. Nipkow, *Programming and Proving in Isabelle/HOL*,
  <https://isabelle.in.tum.de/doc/prog-prove.pdf>, fetched 12 Dec 2026,
  read as text: §2.5.4 to §2.5.6, §3.3, §3.4.
- Rocq 9.1 reference manual, fetched 12 Dec 2026:
  <https://rocq-prover.org/doc/V9.1.0/refman/proofs/writing-proofs/reasoning-inductives.html>,
  <https://rocq-prover.org/doc/V9.1.0/refman/proofs/automatic-tactics/logic.html>,
  <https://rocq-prover.org/doc/V9.1.0/refman/addendum/micromega.html>.
- Stitchwort: `crates/elab/src/cases.rs` (head comment, `node`,
  `visible`, `stuck_sides`, `or_hypothesis`, `by_contradiction`,
  `named_kind`), `crates/elab/src/auto.rs` (head comment, `MAX_PART_DEPTH`,
  `MAX_READS`); `docs/proving-guide.md` §3; `docs/proposals/closer.md`,
  `simp.md` §5, `decide.md` §6.1; `aoc/src/Aoc/Year2026/Day09/`
  (`Day09.sw`, `Spec/Spec.sw`, `Proofs/Correct.sw`, and the AoC
  session's `Proofs/Loop.sw`, read in its checkout); the board entries
  for SW-6694, SW-6695, SW-6696, SW-6707, SW-6708.
- Not read: Isabelle's reference manual on the classical reasoner's safe
  and unsafe rules (the tutorial was used instead); Rocq's `contradiction`
  and `easy` entries (closer.md covers `easy`).
