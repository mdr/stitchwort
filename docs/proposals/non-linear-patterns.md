# Non-linear patterns: the same name twice in a pattern (SW-5877)

**Status:** research note, 4 December 2026, for Matt's decision. Nothing is built.
Written by Claude Fable 5.2.

Claims are marked **[probed]** (main's release binary at `f8258224b`, on the
probe files in this lane's scratch folder, `sw-5877/p/src/Probe/`),
**[source]** (read in the repo), **[docs]** (another language's own manual,
spec, source or mailing list, quoted and linked), or **[inferred]** (my
reasoning, not checked).

## 1. In short

**The problem.** In day 4's `Requirement.merge`, "two exact colours merge
when they are the same colour" has to be written as two names and a test:

```
  | Exactly first, Exactly second => if first == second then Exactly first else Clash
  | _, _ => Clash
```

Matt's wished-for form says it with one name:

```
  | Exactly first, Exactly first => Exactly first
  | _, _ => Clash
```

**What main does with the wished-for form today is the real finding.** It
checks without an error or a warning, and means something else: the second
`first` hides the first one, the arm matches *any* two exact colours, and
the answer is the second. **[probed]** `theorem shadowed: Requirement.merge
(Exactly 1) (Exactly 2) = Exactly 2 := byComputing` checks. The only sign
is an `L-SHADOW` hint, which `check` doesn't show ("1 lint hint, not
shown"). Every language surveyed below either rejects a repeated name or
reads it as equality; none accepts it silently with another meaning.

**The recommendation.**

1. Make a name bound twice in one arm's patterns an **error** now, whose
   message shows the guard to write. This fixes a silent wrong answer, and
   is right whatever is decided next.
2. Do **not** give the repeat the equality meaning for now. A guard already
   says it in one extra clause and gives proofs the same facts, the shape
   is rare in the repo (7 arms in about 31,600), and the equality meaning
   brings back a silent-typo hazard. The error keeps the spelling free, so
   it can be given the meaning later at small cost (section 4 says how).

Today's form that works, with the same term as a hand-written `if`
**[probed]**:

```
  | Exactly first, Exactly second if first = second => Exactly first
  | _, _ => Clash
```

## 2. What other languages do

Three families: repeat means equality; repeat is an error; repeat is
allowed only where the types already force the two parts to be equal.

### Repeat means equality

| Language | What it says | Source |
|---|---|---|
| **Erlang** | Matt is right. A pattern "has the same structure as a term but can contain unbound variables"; a variable bound earlier, in the same pattern or before it, is compared. The reference manual's example: `{_,_} = {1,2}` matches but `{_N,_N} = {1,2}` fails, since `_N` is an ordinary variable. | [Expressions](https://www.erlang.org/doc/system/expressions.html), "Variables" and "Patterns" |
| **Elixir** | "If a variable is mentioned more than once in a pattern, all references must bind to the same value": `{x, x} = {1, 2}` is a `MatchError`. A variable from *outside* the pattern is rebound unless pinned: "Use the pin operator ^ when you want to pattern match against a variable's existing value rather than rebinding the variable." So the pin marks an outer value; an in-pattern repeat needs no mark. | [Pattern matching](https://elixir.hexdocs.pm/pattern-matching.html) |
| **Prolog** | Clause heads are unified with the call, so a repeated variable is the same term: `=/2` is "Unify Term1 with Term2". Unification without the occurs check is unsound on cyclic terms, hence `unify_with_occurs_check/2`, "using sound unification". | [SWI-Prolog manual, 4.6](https://www.swi-prolog.org/pldoc/man?section=compare) |
| **Miranda** | "A pattern can also contain repeated variables, e.g. `(x,1,x)`", which "matches a value only when the parts of the value corresponding to occurrences of the same variable are equal". | [Miranda manual, section 16](https://www.cs.kent.ac.uk/people/staff/dat/miranda/manual/16.html) |
| **Curry** | Multiple occurrences of a variable on a left-hand side "are considered as an equational constraint ... between the arguments": `f x x = g x` "is considered as an abbreviation of the conditional equation `f x y \| x=:=y = g x`". This is the desugaring section 4 would use. | [Curry report 0.9.0](https://www.curry-lang.org/docs/report/curry-report.pdf), section 2.3 |
| **Mathematica** | "`f[x_,x_]` can only stand for expressions in which the two arguments of f are exactly the same." | [Patterns tutorial](https://reference.wolfram.com/language/tutorial/Patterns.html) |
| **Egison** | A research language built around it: its paper lists "efficient backtracking for non-linear patterns" as a design criterion. | [Egi and Nishiwaki, APLAS 2018](https://arxiv.org/abs/1808.10603) |

All of these are either untyped, logic languages, or have one built-in
structural equality on every value, so "equal" needs no choosing.

### Repeat is an error

| Language | What it says | Source |
|---|---|---|
| **Haskell** | "All patterns must be linear —no variable may appear more than once." | [Haskell 2010 report, 3.17.1](https://www.haskell.org/onlinereport/haskell2010/haskellch3.html) |
| **OCaml** | "Patterns are linear: a variable cannot be bound several times by a given pattern." | [OCaml manual, Patterns](https://ocaml.org/manual/5.2/patterns.html) |
| **Rust** | Error E0416, "An identifier is bound more than once in a pattern", whose text adds "Or maybe did you mean to unify? Consider using a guard", with `(x, x2, see) if x == x2 =>`. This is the model for recommendation 1. | [E0416](https://doc.rust-lang.org/error_codes/E0416.html) |
| **Scala** | "The same variable name may not be bound more than once in a pattern." To compare with an existing value, a stable identifier in backquotes "matches any value v such that r == v". | [Scala 2.13 spec, chapter 8](https://scala-lang.org/files/archive/spec/2.13/08-pattern-matching.html) |
| **Python** | "In a given pattern, a given name may be bound only once. This disallows for example `case x, x: ...`"; a dotted name is compared with `==`. | [PEP 634](https://peps.python.org/pep-0634/) |
| **Lean 4** | The elaborator throws "Invalid pattern variable: Variable name `{id}` was already used". | [`PatternVar.lean`](https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/PatternVar.lean) |
| **Rocq** | "A variable name cannot occur more than once in a given pattern." | [Extended pattern matching](https://rocq-prover.org/doc/V9.0.0/refman/language/extensions/match.html) |

**Why Haskell rejects them.** I found no statement of the committee's
reason in a primary source, so I give none as theirs. Two difficulties are
on record from people who were there or are proposing the feature now:

- Simon Thompson (haskell-cafe, 6 May 2025): "Repeated variables in
  patterns were allowed in Miranda", and "In a lazy context there are
  interesting questions about how pattern matches fail", namely "the point
  at which equality tests take place in matching a complex pattern"
  ([message](https://mail.haskell.org/pipermail/haskell-cafe/2025-May/137101.html)).
  In a lazy language `g [x,x] = 37` and the guarded version can differ on
  undefined values.
- The same thread's proposal has to add a class constraint: `f x x = x`
  would get the type `Eq a => a -> a -> a`. A pattern would then run a
  user-written `==`, which Haskell does not require to be a real equality.

Neither applies to Stitchwort: see section 3.

### Repeat allowed only where forced by types

- **Agda.** By default "No variable should occur more than once on the
  left-hand side of a single clause." Where one argument's value is fixed
  by another's pattern, it is written as a dot pattern, which "is not
  matched against to determine the result of a function call. Instead it
  serves as checked documentation of the only possible value at the
  respective position": `root .(m * m) (sq m) = m`
  ([Function definitions](https://agda.readthedocs.io/en/latest/language/function-definitions.html)).
  No test runs; the equality comes from unifying indices.
- **Lean 4** has the same idea as inaccessible patterns: "some explicit
  terms in patterns are forced into a particular form in order to make an
  expression type check" ([Theorem Proving in Lean, Induction and
  Recursion](https://lean-lang.org/theorem_proving_in_lean4/Induction-and-Recursion/)).
- **Idris 2** lets the repeat stand without a mark in that case: in
  `natToBin` "there is a function in the patterns (`+`) and repeated
  occurrences of `j`", and "this is allowed because another argument has
  determined the form of these patterns"
  ([Views and the "with" rule](https://idris2.readthedocs.io/en/latest/tutorial/views.html)).
  I could not verify what Idris does with a repeat that is *not* forced, so
  I say nothing about it.

So in the dependently typed family a repeat never runs an equality test:
it records an equality the checker already has.

### Term rewriting

A rewrite rule whose left side repeats a variable is *non-left-linear*
(a rule is left-linear "if no variable has more than one occurrence" on
its left). The standard confluence results are stated for left-linear
systems: an orthogonal or weakly orthogonal system is by definition one
where "all rules are left-linear" ([Endrullis, Grabmayer, Hendriks and
Klop](https://ar5iv.labs.arxiv.org/html/0911.1009)). That matters for
systems where rules fire in any order. Stitchwort's arms are tried top to
bottom on values, so it does not arise here **[inferred]**. Mathematica
and Curry, above, are the rewriting systems that allow such rules.

## 3. What it would mean in Stitchwort

**Which equality.** There is only one candidate, and it is a good one.
`==` is `DecEq`: **[probed]** `f == g` on functions fails with "no `DecEq`
instance for `Nat → Nat` ... functions can't be compared". A `DecEq`
instance decides the proposition `x = y`, the kernel's equality, with
proofs both ways. So a repeated name could mean real equality, never a
user-written approximation. That is Haskell's second difficulty gone. The
first is gone too: Stitchwort's functions are total and guards may not
perform operations (`docs/proposals/pattern-guards.md`, section 1
**[source]**), so when the test runs can change cost but never the result
**[inferred]**.

**Types without it.** The same errors a guard gives today **[probed]**:
`E-INSTANCE-NONE` for a function type, and for a type variable "`a` is a
type variable: ask for its instance with `[auto decEq: DecEq a]`".

**Float.** `Float` has `DecEq` (`std/Float/Float.sw:86` **[source]**), on
the bits with one canonical NaN, so NaN equals itself and `0.0` differs
from `-0.0` (`Float.sw:3-5` **[source]**; **[probed]** a guard `f == g` on
two NaNs is `True`). A repeated name would follow that, which is at least
consistent with `=`.

**What proofs get.** Everything a guard written as a proposition gives
today, with nothing new to build:

- **[probed]** `| Exactly first, Exactly second if same: first = second =>`
  puts `same: first = second` in the arm.
- **[probed]** Below a decided proposition, the `else` side has the
  mismatch: the goal there showed `same: a ≠ b`.
- **[probed]** In a proof's `match` the guard refines the goal: with the
  arm above, `if first = second then Exactly first else Clash` "computes
  to `Exactly first`".
- **[probed]** A statement about the function unfolds to an ordinary
  `if`: `mergeProp (Exactly a) (Exactly b) = Clash` "computes to `(if a =
  b then Exactly a else Clash) = Clash`".

**The term.** Two things were checked with `stitchwort dev term --full`:

- **[probed]** An arm with a guard prints the same kernel term as the arm
  with the hand-written `if`, for both spellings of the test, and
  `theorem sameFn: merge = mergeIf := byComputing` checks. (`dev term`
  prints the term, not its hash; identical print is my evidence for
  identical hash. `pattern-guards.md` section 1 states the same
  **[source]**.)
- **[probed]** The two spellings are *different* terms. `first == second`
  gives `if (first.decEq second).holds then …` (a `Bool` test, which gives
  the arms no fact); `first = second` gives `if first = second then …`
  (the decision, which gives both facts).

So a repeated name would be defined as the proposition form: the term of
`| Exactly first, Exactly second if first = second => …`. Day 4 today uses
`==`, so rewriting it either way changes that definition's hash and the
shape its proofs see.

**Coverage and redundancy.** Already answered by guards (D2371): a guarded
arm covers nothing. **[probed]** A definition whose only arm is guarded
gives `E-NONEXHAUSTIVE`, "this arm has a condition, so it covers nothing".
A repeat would be the same: `| x, x => …` alone is not exhaustive, and no
later arm is redundant because of it. The Haskell-list worry that the
complement of a non-linear pattern can't be written as a pattern doesn't
bite, because arms are ordered and the later arm is told `first ≠ second`
as a fact, not as a pattern.

**`match induct`.** A guarded definition gets its induction principle,
with the guard as a hypothesis of its case
(`examples/accept/match-induct-guarded-overlap-several.sw:59-63`
**[source]**, a definition with `if h: x = y`). A repeat lowered to a
guard would get the same **[inferred]**.

**The formatters.** `| Exactly first, Exactly first => …` already lexes,
parses and checks **[probed]**, so neither the error nor the equality
meaning changes the lexer, the parser, the Rust formatter or `tools/fmt`:
it is a change in lowering or the elaborator only **[inferred]**. A new
marker (section 5, design C) would touch all four, and a `tools/fmt`
slice's grammar, which is Matt's scope (D3688).

**The error for repeated names today.** There is none in patterns
**[probed]**:

| Written | Today |
|---|---|
| `\| Exactly first, Exactly first => Exactly first` | checks; second hides first; `L-SHADOW` hint, hidden by `check` |
| `match p with \| (x, x) => True \| _ => False` | checks; `W-REDUNDANT` on the `_` arm is the only visible clue |
| `\| [x, x, ..rest] => x` | checks; hint only |
| lambda `x x => x` | checks; hint only |
| `def two (x: Nat) (x: Nat)` | `E-DUPLICATE-PARAMETER`: "`x` is already a parameter of `two`" |

The header is an error and the arm is not. `L-SHADOW`'s note says "two
things with one name in one scope read as one", which is the right
diagnosis at the wrong severity.

## 4. The equality meaning, if it is wanted later

Design A, the Curry and Elixir rule, in one paragraph. The first
occurrence of a name in an arm, left to right, binds it. Each later
occurrence in the same arm is replaced by a fresh variable `v'`, and the
arm gets the guard `v = v'`, before any guard the user wrote. Or-pattern
alternatives each bind the name once, as now. `_` never tests. A name from
outside the arm is not compared: it is hidden, as now, with `L-SHADOW`
(Elixir's split, without needing its pin). Everything in section 3 then
follows from guards as they stand.

Two points an implementation note would have to settle, which I did not
probe:

- **Forced repeats.** Where the types already make the two parts equal
  (an index of `Fin n` or a length), the right meaning is Agda's and
  Idris's: no test, no `DecEq` needed. The lowering would have to ask the
  checker before adding a guard.
- **One variable or two in the arm.** A guard leaves `second` in the goal
  with `same: first = second` beside it. Substituting, so the arm's goal
  mentions only `first`, reads better and is what the dependently typed
  languages do, but it is a different term from the guard's.

## 5. Pitfalls and alternatives

**Pitfalls of the equality meaning (design A).**

- **A typo becomes a test.** Writing `first` twice by mistake (a copied
  arm) would check and quietly add a condition; nothing is unused, so no
  lint fires. Rust's E0416 text opens with "Please verify you didn't
  misspell identifiers' name" for this reason. The only backstop is that
  the arm then covers nothing, so a function with no catch-all fails
  `E-NONEXHAUSTIVE`; `merge`, with its `_, _` arm, would not.
- **Hidden cost.** `| tree, tree =>` is a whole-structure comparison with
  no `==` on the page. The cost-bound work would count it correctly, but a
  reader wouldn't see it **[inferred]**.
- **Two rules for one spelling.** Repeat inside an arm compares; the same
  name from outside is hidden. Elixir has exactly this split and needed
  the pin to make it livable.
- **`_first, _first`** would compare, as Erlang's `{_N,_N}` does, though a
  leading `_` elsewhere says "unused".
- **Order.** Constructors first, then the equalities left to right, then
  the user's guard. Only cost depends on it (section 3).
- **Readability.** Good for `Exactly first, Exactly first`; worse when the
  two occurrences are far apart or deep in different patterns.

**Alternatives.**

| | Design | For | Against |
|---|---|---|---|
| **B** | Error on a repeat; write the guard (`if first = second`) | Fixes today's silent wrong answer. Nothing implicit. No syntax, formatter or proof work. Rust, Scala, Lean, Agda default, OCaml, Haskell, Python all do this | One more clause than the wish |
| **A** | Repeat means equality (section 4) | Reads as the problem is said. Sound here (one lawful equality, total). No parser or formatter change | Typo hazard; hidden cost; rare shape |
| **C** | A marker on the repeat, such as `Exactly =first` | Explicit; a typo can't trigger it | New syntax in the parser, both formatters and a `tools/fmt` slice's grammar; barely shorter than the guard; no precedent (Elixir's pin and Scala's backquotes mark *outer* values, Agda's dot marks a *forced* one) |
| **D** | Leave as is | No work | Keeps the silent wrong answer |

B is not in tension with A: it is A's first stage, since the error is what
frees the spelling.

## 6. How often the shape occurs

A grep for an arm, on one line, that tests two of its own pattern
variables with `==` or `=` (as `=> if a == b then` or as a guard). Rough:
it misses tests split over lines or on fields.

| Tree | Arms (`\|` lines) | Arms of this shape |
|---|---|---|
| std (`crates/elab/src/std`) | 10,611 | 4 |
| `aoc/src` | 5,830 | 2 |
| `tools/` | 14,764 | 1 |
| `games/rogue` | 431 | 0 |

The seven: `List.indexOf` (`List/Index.sw:262`), `List.stripPrefix`
(`List/Toolkit.sw:444`), `List.lookup` (`Toolkit.sw:508`),
`List.removeFirst` (`List/Sort.sw:188`), day 4's `merge`
(`Day04.sw:32`), `valueAt` (`Aoc/Common/Placement.sw:12`) and
`firstDifference` (`tools/fmt/src/Fmt/DocDump.sw:242`). Only `merge` has
Matt's shape, where the unequal case falls to the catch-all. The other six
do real work in the `else` (usually the recursive call), so a repeat would
turn one arm with an `if` into two arms, which is no shorter. (`examples/`
has 23 more, mostly test fixtures that define their own list equality.)

## 7. Recommendation

Build B now: a repeated name in one arm's patterns, or in one lambda's
parameters, is an error that names both places and shows the guard, in the
manner of Rust's E0416. Leave A unbuilt. The guard is one clause longer
than the wish, has the same term as the hand-written `if`, and already
gives proofs the equality, the mismatch and the refinement. One arm in the
repo would read better with A; six would not change length; and A
re-opens, in a quieter form, the hazard B closes. If the shape turns out
to be common in later AoC days, A is then a lowering change on top of B.

## 8. Decisions for Matt

The brief gave no D base; the highest I saw in use is D3944, so these are
numbered from D3945. The orchestrator should renumber if those are taken.

**D3945: make a name bound twice in one arm an error?** [rec: yes]
- *The problem.* `| Exactly first, Exactly first => Exactly first` checks
  today and returns the second colour for any two colours. Nothing visible
  says so.
- *The change.* A new error (working name `E-PATTERN-REPEAT`) for a name
  bound twice in the patterns of one arm or the parameters of one lambda:
  "`first` is bound twice in this arm; to match only when the two are
  equal, give the second its own name and add `if first = second`".
- *What it should do.* Matt's wished-for line stops with that message
  instead of computing the wrong thing. Existing code that relies on the
  hiding (flagged today only by the `L-SHADOW` hint) has to rename one
  name; how many places that is was not measured, as it needs a
  whole-repo lint run.

**D3946: should the repeat then mean "these are equal" (design A)?**
[rec: not now; decide again if the shape shows up more]
- *The problem.* The guard form costs one clause and a second name where
  the wish has neither.
- *The change.* A repeat in an arm becomes shorthand for the guard `first
  = second'`, as in Elixir, Miranda and Curry (section 4).
- *What it should do.* Day 4's `merge` reads as wished, with the term of
  the `if first = second` form. Estimated to help 1 of the 7 arms found;
  the cost is the typo and hidden-cost hazards of section 5. A "yes" needs
  an Opus design note first for the two open points in section 4.

**Calls I made.** The equality is `DecEq`'s proposition form, not `==`'s
`Bool` (it is the one that gives facts). A name from outside the arm keeps
today's hiding and its lint. Design C (a marker) is not worth a D question.

## 9. Stages

Estimates are agent time, set at about a third of what I would first say.

| Stage | What | Model | Estimate | Targeted tests |
|---|---|---|---|---|
| 1 | D3945: the error in lowering (`crates/syntax/src/lower/`, beside the duplicate-parameter check), its `docs/codes/` page and `explain` entry, `docs/syntax.md` (patterns) and the guide's pattern page; `L-SHADOW` stops reporting the same-arm case; fix the repo's own offenders as the build finds them | Opus (core language: patterns) | 40 min | new `examples/reject/pattern-repeat-*.sw` (arm, tuple, list, lambda) and an `examples/accept` or-pattern that binds a name once per alternative; the `L-SHADOW` tests in `crates/driver/tests/elaboration/lints.rs` by name |
| 2 | Day 4's `merge` as a guard with `first = second`, its proofs adjusted | Sonnet | 15 min | `check` of the day 4 namespace only |
| 3, only on a D3946 yes | Design note for A: forced repeats, one variable or two, equations and `match induct` case shapes, error wording when `DecEq` is missing | Opus, reviewed on Fable if it touches what the kernel is given | 45 min | none (paper) |
| 4, after 3 | Build A in lowering on top of guards; guide and `docs/syntax.md`; a feature-tour page | Opus | 60 min | named examples for facts, coverage, `match induct` and missing `DecEq`; hash snapshots unchanged for existing code |

Stage 1 needs no parser, formatter or `tools/fmt` change (section 3), so
the "two formatters behave the same" rule is met by doing nothing; the
lane should confirm that with one `stitchwort fmt` round trip of a reject
file.

## 10. Findings

1. **A repeated name in an arm silently hides the first** (section 1).
   This is a correctness trap in the language as it stands, separate from
   the feature. Covered by D3945.
2. **`x == y` and `x = y` in a guard or an `if` are different terms**
   (`(x.decEq y).holds` against the decision), and only the second gives
   the branches a fact. Code that writes `==` in an `if` it later proves
   things about is choosing the weaker form without knowing. A lint, or a
   line in the proving guide, may be worth a ticket; I did not check
   whether one exists.
3. **Lambda parameters** `x x => x` are accepted while `def two (x: Nat)
   (x: Nat)` is `E-DUPLICATE-PARAMETER`. Stage 1 covers it.
4. **`dev term` has no way to print a definition's hash**, and `check
   --index` doesn't carry one, so "same hash" had to be argued from "same
   printed term". A `--hash` flag would make such probes exact.
5. **`check` hides the only hint** for finding 1 ("1 lint hint, not
   shown"). Independent of D3945, a hint about a name hiding another in
   the same pattern deserved to be louder.

## 11. Not covered

- How much existing code repeats a name in one arm (needs a whole-repo
  lint run, which a lane may not do).
- Behaviour of a repeat at an indexed type (`Fin n`): my probe lacked the
  import and I did not rerun it.
- The committee's own reason for Haskell's rule, and what Idris does with
  an unforced repeat: no primary source found.
- Klop's counterexample for non-left-linear rewriting: I could not reach
  a primary source that states it, so it is left out.

## 12. Working friction

- **`design.md` against the brief.** `dev/briefs/design.md` forbids any
  `stitchwort` run and asks for one file in `docs/proposals/` and a commit;
  the brief overrode all three, and said so, which was enough. No time
  lost.
- **No D base in the brief.** `design.md` says to number questions "from
  the D base your brief gives". I took the highest number in `git log`
  plus one. A line in the brief would settle it.
- **zsh and `=word`.** `echo ==E` and `echo =====` failed with "=E not
  found" (zsh's `=command` expansion) and cost two reruns, about a minute.
  A line beside the GNU `sed` note in `CLAUDE.md` ("quote any word that
  starts with `=`") would have saved it.
- **Probe imports.** `Fin` and `Float` are not in the prelude, and
  `match induct` takes a call in brackets and case names, not patterns;
  each cost one failed probe. The crib at the top of `docs/syntax.md` could
  list the common `import Std (…)` names and one `match induct` line.
- **Fetching long manual pages.** Theorem Proving in Lean's chapter is
  216,000 characters and the fetch tool reads 100,000 at a time, so the
  inaccessible-patterns section took three calls and still wasn't reached;
  I quoted the chapter's shorter mention instead. A PDF (the Curry report)
  came back as raw bytes and needed `pdftotext` through `nix shell`.
  About three minutes in all.
