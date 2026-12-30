# Proving guide for agent lanes

For an agent proving theorems in Stitchwort: AoC days, the roguelike, the
formatter, services, the standard library (std). This page is the core: read
all of it. The rest is in pages under [proving/](proving/); the first table
says which ones your work needs.

[syntax.md](syntax.md) is the reference for every construct. Where the guide
and syntax.md disagree, syntax.md is right: fix the guide.

## What to read besides this page

| Your work | Read (size) |
|---|---|
| Library lemmas | [library.md](proving/library.md) (5 KB), [statements.md](proving/statements.md) (12 KB), [misleading-statements.md](proving/misleading-statements.md) (8 KB), [cheap-proofs.md](proving/cheap-proofs.md) (4 KB) |
| An AoC day | [statements.md](proving/statements.md) (12 KB), [misleading-statements.md](proving/misleading-statements.md) (8 KB), [order-of-work.md](proving/order-of-work.md) (11 KB), [induction.md](proving/induction.md) (7 KB); [cost-bounds.md](proving/cost-bounds.md) (5 KB) for a bound on running time |
| The formatter | [walking.md](proving/walking.md) (3 KB), [reify.md](proving/reify.md) (2 KB), [decisions.md](proving/decisions.md) (4 KB), [several-cases.md](proving/several-cases.md) (3 KB), [cheap-proofs.md](proving/cheap-proofs.md) (4 KB) |
| Services and databases | [reify.md](proving/reify.md) (2 KB), [equal-computations.md](proving/equal-computations.md) (5 KB), [laws-across-abilities.md](proposals/laws-across-abilities.md) (22 KB) |
| Any, when it comes up | [errors.md](proving/errors.md) (21 KB) at an error; [performance.md](proving/performance.md) (6 KB) when a check is slow; [behaviours.md](proving/behaviours.md) (11 KB) when something acts oddly; [small-proofs.md](proving/small-proofs.md) (12 KB) to shorten a proof; [tactics.md](proving/tactics.md) (9 KB) on how a tactic works; [finding-lemmas.md](proving/finding-lemmas.md) (9 KB) on search; [rules.md](proving/rules.md) (4 KB) for the reasons behind the rules |

## 1. Rules

If you break one, say so in the report. Reasons and examples:
[rules.md](proving/rules.md).

1. **Never weaken a statement to make a proof go through.** Don't change the
   conclusion, add a hypothesis or narrow a type. If a hypothesis really is
   needed, list it in the report under "Not proved", with why.
2. **Prove against a spec in the problem's own words**, kept apart from the
   program. A spec copied from the program proves nothing.
3. **Run `stitchwort audit` on the namespaces you touched, and read every
   line**, before you report. Fix each `✗`, or list it as not proved. For each
   `!`, check whether the hypotheses contradict each other; a closed theorem
   that applies the lemma to real arguments shows that they don't.
4. **No new `opaque` definition just to get past a check.** Each one has a
   comment saying why, and a line in the report.
5. **Say "not proved" honestly.** Unfinished, proved under an added
   hypothesis, or only tested: all are "not proved".
6. **Break the program once, and see the proofs fail.** Then put it back.

### Writing statements

In full, with examples: [statements.md](proving/statements.md).
What a statement can check and still not say:
[misleading-statements.md](proving/misleading-statements.md).

- Use the operators: `a ∧ b`, `a ∨ b`, `¬p`, `a ↔ b`, `x ≠ y`, `∀ (x: T) => p`,
  `∃ (x: T) => p`.
- A `Bool` test stands as a statement: `(h: xs.any p)`, not `… = True`. A
  statement with no proof is `Void`, not `False`.
- Put variables and named premises before the colon:
  `theorem plusZero ∀ (n: Nat): n + 0 = n`.
- Up to three facts that belong together are joined with `∧`. Past three, use
  a record of propositions with a name for each fact.
- A fact that callers want alone is a theorem of its own.
- Take a test's fact apart with patterns, `h.left` or `.read`, not with a
  helper lemma.
- Build and open `∃` and `∧` with tuples: `(7, big, square)`,
  `let (n, _, square) := lemma xs`.
- A value that a later argument or the result fixes is implicit, `[a: Bool]`,
  so that no caller writes `_`. Keep explicit what callers must give.
- Lists have brackets, `[x, ..xs]`. An ability row's result has no
  parentheses: `{Fail} List Nat`.
- `a && b && c` is `a && (b && c)`: `Bool.andRight` gives `(b && c) = True`.
- The compiler applies congruence lemmas (`…Cong`) itself, so keep the shape
  of their parameters.

### Where a fact lives

A new predicate is one of four things (D3479;
[the reasons](proposals/bool-and-prop.md#61-the-rule-a-std-author-follows)).
Ask in this order:

1. **Will a program branch on it, filter by it or store it?** A test: a
   function to `Bool`, and the fact is the test (`a ≤ b`, `k ∈ set`,
   `c.isDigit`). Don't define a proposition for it as well.
2. **Does it follow the shape of some data?** A proposition by recursion on
   that data (`List.All`, `List.Pairwise`), with a `Decidable` instance if
   its parts can be decided.
3. **Is it a derivation with choices**, several ways to reach one
   conclusion? An inductive family.
4. **Otherwise** a statement: `∀`, `∃`, `∧` and `=` over the above.

A lemma about a test is an equation between `Bool`s where both sides are
tests, never a `= True ↔` twin; one about a proposition is a `↔` where it
holds both ways. Write a negative fact as `¬p`.

### A statement that spells out a match

Put the `match` in a small helper definition, and state the theorem about the
helper. Otherwise you may get `W-UNREACHABLE` or `E-AUTO-NONE`:
[why, with an example](proving/statements.md#a-statement-that-spells-out-a-match).

## 2. Workflow

Each step in full: [order-of-work.md](proving/order-of-work.md).

1. **State it with `?`, and read the goal.** `stitchwort check FILE` prints
   the goal at each `?`. An open `?` is only a warning there; `check --strict`
   and `audit` fail on it. Later theorems can use a lemma that still has a `?`.
2. **Look for a counterexample before you prove**:
   `stitchwort check --counterexamples --verbose NAMESPACE`. `✗` means that the
   statement is false. `!` means that no input met the hypotheses. `~` is
   evidence, not a proof.
3. **Search for a lemma** before you write one (section 5). Then keep your own
   lemmas small: one fact each, about any list or function rather than the
   program's large one.
4. **Take the smallest tool that does it**, from the top of the table in
   section 3: compute, then `cases` or `arithmetic`, then one `rewrite`, then
   `rewrite repeatedly`, then induction.
5. **Check one theorem at a time**: `stitchwort check --only
   NAMESPACE.theorem`. For several, repeat `--only` or put commas between
   them: a second name after a space is read as a namespace to check
   (`E-NAMESPACE-UNKNOWN`). Check the whole namespace once at the end. A
   namespace is the name on the file's `namespace` line, not its path. Edit a
   namespace that many others import as few times as you can.
6. **Experiment in a scratch file** outside the repo: `stitchwort check
   file.sw`. It sees only std.
7. **Comment sparingly.** A theorem whose proof runs over about 15 lines ends
   its doc with the proof idea, in a sentence or two. Don't narrate steps.
8. **State, don't chain**: see below.
9. **Leave out or name a lemma's arguments.** Write `_` for one that is fixed
   by the rest. With more than about four left, name them:
   `lemma (tree := later) (rest := k) h`.

`stitchwort test` runs a program's `test`s. It proves nothing.

### State, don't chain

- Two or more equalities (or `↔`s) in a row are a `calc`, one line for each
  step, not nested `Eq.trans`.
- After about three `rewrite` rules, or before a step that depends on the
  result, state the fact reached: `let reached: a + b = b + a := rewrite …`.

## 3. Tools, and when each fits

| Goal | Tool |
|---|---|
| Both sides compute to the same value, or the goal computes to `Unit` | `byComputing` |
| It follows from parts of the facts in scope, with no split | `byFacts`, `byFacts [lemmas]` |
| Finitely many cases, each closed by computation, a hypothesis or arithmetic | `cases` |
| Linear arithmetic on `Nat`/`Int` from facts in scope | `arithmetic`, `arithmetic [facts]` |
| An equation of polynomials | `algebra`, `algebra [h]` |
| A closed decidable proposition | `byDecision` |
| A `Bool` property of every value of a finite type, more than 64 cases | `Finite.check` |
| Replace one side of an equation inside the goal | `rewrite` |
| Rewrite with several equations until none fits, then close | `rewrite repeatedly [rules]` |
| A chain of `=`, `<=`, `<` steps, or of `↔` steps | `calc` |
| The goal runs a helper with abilities (`authenticate request`, a parser of a line) under handlers, and you don't want to open the helper | `match reify (() => helper args) with`, or `rewrite Throw.isItsResult (() => helper args)` |
| Induction | recursion in the theorem (structural, or `decreasing`) |
| Induction that follows a function's own cases | `match induct (f args) with` |
| Induction over a nested type (`List T` inside `T`) | `T.induct`, `T.inductMem`, `T.size` |
| What a parser gives or reads (`Parse.Gives`, `Parse.ReadsIn`, `Parse.ReadsAt`), or that two runs follow each other (`Parse.Follows`) | `byWalking [lemmas] then t` |

How each one works, what it doesn't do and what to write then:

- [tactics.md](proving/tactics.md): `byComputing`, `cases`, `arithmetic`,
  `rewrite`, `rewrite repeatedly`, `match e:`, `calc`.
- [decisions.md](proving/decisions.md): `auto`, splitting on a decision or an
  `if`, `byDecision`, `Finite.check`.
- [induction.md](proving/induction.md): recursion, `decreasing`,
  `match induct`, an arm's equations (`f.eq1`), nested types.
- [walking.md](proving/walking.md): `byWalking`.
- [reify.md](proving/reify.md): `match reify`.

### Finishing small proofs

Before you write a term by hand, try `rewrite repeatedly [h1, h2]` for a
conjunction, `cases` for arms that all close the same way, an or-pattern for
arms with the same text, and `_` for arguments that the goal fixes. What each
replaces and costs: [small-proofs.md](proving/small-proofs.md).

### Finishing from the facts: `byFacts`

`byFacts [lemmas]` takes facts apart and applies them, without splitting into
cases. It uses only the lemmas you name. With a split first: `cases then
byFacts`. [More](proving/small-proofs.md#finishing-from-the-facts-byfacts).

### One proof for several cases

Write a repeated arm once: `| Inl same | Inr same => …`, or a catch-all after
the arms that differ. A catch-all alone splits nothing.
[several-cases.md](proving/several-cases.md).

### Behaviours lanes rediscover

Details and examples: [behaviours.md](proving/behaviours.md).

- `&&` and `++` group to the right, and `&&` binds looser than `=`.
- `!=` in a statement is a proposition. For the test, write
  `(a == b) = False`.
- `if x = y` gives a proof the equation; `if x == y` gives the fact of a test.
- `rewrite` takes an equation, not a definition's name: use `f.unfold x` or
  `f.eq2`.
- `match h: e` and a guard also change the hypotheses that mention `e`. A
  fact in a record's field needs a `let` of its own first.
- No proof is ever looked into: only a theorem's statement counts, and an
  unknown that occurs only in a proof has to be written out.
- `h: x ∈ [y, ..ys]` is `y = x ∨ x ∈ ys`, the list's element on the left:
  `match h with | Inl same => … | Inr later => …`, and `same.flipped` is
  `x = y`.
- Import a name from its namespace: `import Std.List (map)`.
- There are no named holes: `?name` is an error. Blocks go by indentation,
  without braces.
- Two sides that print the same may differ in a variable that a `match`
  carries along, which the error's note names: split what the `match` tests.

### Cost bounds through a `{Fail}` computation

State a helper with the cost equation as its first hypothesis, and apply it
with `_` for the unknowns and `byComputing` for the equation:
[cost-bounds.md](proving/cost-bounds.md).

### Proving two effectful computations equal

Compare them one operation at a time, with `Eq.cong` and `Quot.funext`, and
give each continuation a `def`:
[equal-computations.md](proving/equal-computations.md).

## 4. Common errors and what they usually mean

`stitchwort explain CODE` describes any code. The links lead to what lanes
have learnt about it.

| Code | Usually means, and what to do |
|---|---|
| [`E-CANNOT-INFER`, `E-UNSOLVED`](proving/errors.md#e-cannot-infer) | a type or an implicit argument isn't known yet: annotate it, or give it with `[x := …]` |
| [`E-REFL`](proving/errors.md#e-refl) | the sides don't compute to the same value: split a variable, use a lemma, or the statement is false |
| [`E-CASES`](proving/errors.md#e-cases) | a case is left open: read its hypotheses; prove it with `cases then t` |
| [`E-CASES-BUDGET`](proving/errors.md#e-cases-budget) | over 64 cases or too much computing: name what to split, or use `Finite.check` |
| [`E-ARITHMETIC`](proving/errors.md#e-arithmetic) | a fact is missing: pass it in `arithmetic […]`; if the goal has unknowns, give the arguments |
| [`E-MATCH-MOTIVE`](proving/errors.md#e-match-motive) | something else in the type depends on what is matched: use a helper with a written signature |
| [`E-REWRITE-NOTHING`](proving/errors.md#rewriting-and-matching) | the left side isn't in the goal, often because the goal computed past it or a `match` already used it |
| [`E-REWRITE-NO-RULES`](proving/errors.md#rewriting-and-matching) | the definition's calls already compute: `byComputing` |
| [`E-REWRITE-MOTIVE`](proving/errors.md#rewriting-and-matching) | a proof in the goal is about that term: rewrite a larger term, or use `calc` |
| [`E-REWRITE-PREMISE`](proving/errors.md#rewriting-and-matching) | the rule has a premise that isn't a hypothesis: give it in the rule |
| [`E-REWRITE-NO-GOAL`](proving/errors.md#rewriting-and-matching) | no goal is known there: `rewrite p then t`, `rewrite p at h`, or add the type |
| [`E-REWRITE-BUDGET`](proving/errors.md#rewriting-and-matching) | comparing cost too much: give the rule its arguments, or use `calc` |
| [`E-REWRITE-RULE`](proving/behaviours.md) | the rule isn't an equation, perhaps a definition's name: `f.unfold x`, `f.eq1` |
| [`W-MATCH-NOT-FOUND`](proving/errors.md#rewriting-and-matching) | the `match` changed nothing: write the expression as the goal shows it; nest one `match` for each decision |
| [`W-REWRITE-UNCONFIRMED`, `W-MATCH-UNCONFIRMED`](proving/errors.md#rewriting-and-matching) | the goal is too large to search in full: a copy inside a call may be left |
| [`E-AUTO-NONE`, `E-AUTO-FALSE`, `E-AUTO-STUCK`](proving/errors.md#what-auto-cant-decide) | nothing decides it; it is false; it depends on an unknown value: establish it first with `if h:` or `match h:` |
| [`E-TERMINATION`, `E-DECREASING`](proving/errors.md#e-termination) | a recursive call isn't seen to get smaller: `decreasing e`, a guard, or `[decreasing := …]` |
| [`E-RESOURCE`](proving/errors.md#e-resource) | the checker gave up, usually computing something large: make the large part a variable |
| [`E-TYPE-MISMATCH`](proving/errors.md#e-type-mismatch) | with a computed type that looks strange: give the lemma its arguments |
| [`E-REIFY`](proving/reify.md) | `match reify` needs a closed row, not `{Fail \| e}` |
| [`E-ABILITY`](proving/equal-computations.md) in a theorem | a theorem can't perform an operation: put the computation in a `def` |
| [`W-UNREACHABLE`](proving/statements.md#a-statement-that-spells-out-a-match) in a statement | a hypothesis rules out an arm: put the `match` in a helper |

## 5. Finding lemmas

Std has thousands of theorems: search before you write one. More about each
command: [finding-lemmas.md](proving/finding-lemmas.md).

```
stitchwort search --at FILE:LINE                        # what closes the `?` there
stitchwort goal --at FILE:LINE[:COL]                    # the goal there; needs no `?`
stitchwort doc NAME                                     # what a function does, and its theorems
stitchwort search 'List.length ((_: List _) ++ _) = _'  # a statement's shape
stitchwort search '⊢ Not (Less = Greater)'              # conclusions only
stitchwort search --rewrite 'List.map (List.map _ _) _' # equations to rewrite with
stitchwort search 'Nat → List _ → List _' --definitions # a function by its type
stitchwort search --duplicates NAMESPACE                # your theorems that exist already
grep -rnE "^theorem Nat\.[a-z]*[Mm]od" crates/elab/src/std  # by name
```

`STITCHWORT_SEARCH_EXPLAIN=NAME` says why a search didn't offer a lemma.
Import what you use: `import Std (Nat)` for `Nat.modLt`. If std lacks a lemma,
prove it in your namespace and name it in the report.

### Checking, auditing and testing a std lemma

```
stitchwort check --std Nat/Arith.sw       # the file, proofs included
stitchwort test --std Nat/Arith.sw        # runs its tests
stitchwort audit Std.Nat.addComm          # one lemma, by its full name
stitchwort dev examples Nat/Arith.sw      # the examples in its docs
```

More, and what to know before you add to std: [library.md](proving/library.md).

## 6. Performance pitfalls

The checker compares terms by computing them.
[performance.md](proving/performance.md) has the details.

- `stitchwort check --no-cache --timings NAMESPACE` lists the slowest
  theorems.
- State a lemma for any `n`, not for a large number. Give a theorem a
  parameter: a statement without one is computed in full.
- Give `rewrite` rules their arguments.
- `opaque` is right when proofs need a definition's name and properties, not
  its computation.
- State facts about a `{Fail}` function through a small named wrapper, and
  leave `{Fail}` off a step that never fails.

### Keeping proofs cheap to check

Readability comes first. When a theorem takes a second or more, prove a side
fact as a lemma about the small value it concerns, away from large
hypotheses: [cheap-proofs.md](proving/cheap-proofs.md).

## 7. The report

A proof lane's report says, in this order:

- what is proved, each theorem in plain words;
- **Not proved**: unfinished theorems, hypotheses added (each, with why),
  what's only tested;
- the `stitchwort audit` summary line, and what each `!` turned out to be;
- that breaking the program made the proofs fail (which change, which
  theorem);
- new `opaque` definitions and why;
- friction: missing std lemmas, misleading messages, slow checks, with
  file:line, so they can become tickets.
