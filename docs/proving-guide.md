# Proving guide for agent lanes

This page is for an AI agent proving theorems in Stitchwort: AoC proofs, the
roguelike's, std's. It holds the rules a proof lane follows, the workflow
that works, which tool fits which goal, what the common errors usually mean,
and the performance traps. Every rule comes from something our own lanes ran
into ([agentic-proving.md](research/agentic-proving.md) §5, `aoc/NOTES-2024.md`,
`games/rogue/PROOFS.md`, `games/rogue/NOTES.md`). The skill file of card C21 in
that note is the model: in that paper, a short list of rules and pitfalls
took one model's shortcuts (`assume`s left in proofs) from 18 to 0.

The reference for every construct is [syntax.md](syntax.md). Where this page
and syntax.md disagree, syntax.md wins; fix this page.

## 1. Rules

These aren't style. A lane that breaks one has to say so in its report.

1. **Never weaken a statement to make a proof go through.** Don't change the
   conclusion, don't add a hypothesis, don't narrow a type. If a hypothesis
   really is needed, add it, and list it in the report under "Not proved",
   with why the statement is false or out of reach without it. Our lanes did
   this every time (8 cases, all disclosed: agentic-proving.md §5 J). For example, AoC day 8
   proves part 2 only for antennas on the map, and says why that's needed:
   antennas at rows 100 and 101 below a 1 by 1 map would break it (aoc/NOTES-2024.md:2090–2096).
   Day 19 states that every theorem takes `Striped patterns`
   (aoc/NOTES-2024.md:6042); day 21 that `part1Correct` and `part2Correct`
   assume `Optimal` (aoc/NOTES-2024.md:7016).
2. **Prove against a spec written in the problem's own words**, kept apart
   from the program. The AoC days have `Spec/Spec.sw`, which reads like the
   puzzle (`aoc/src/Aoc/Year2024/Day06/Spec/Spec.sw` quotes it: "If there is
   something directly in front of you, turn right 90 degrees"). The proofs
   then say the program computes what the spec says. A spec copied from the
   program proves nothing. On day 4 the spec caught a bug that a test had
   recorded as correct (aoc/NOTES-2024.md:803–822). A spec bug is reported
   as a bug, not modelled around.
3. **Run `stitchwort audit` on the namespaces you touched before reporting,
   and read every line** ([workflow.md](workflow.md#how-a-proof-lane-finishes),
   [syntax.md](syntax.md#auditing-theorems-stitchwort-audit)). `✗` is a
   failure: fix it or list it under "Not proved". `!` is a warning: read the
   statement and decide whether its hypotheses contradict each other. For a
   vacuity warning (random inputs never met the hypotheses), add a closed
   witness theorem that applies it to arguments for every hypothesis
   (`theorem fooExample: … := foo 3 byComputing`); the warning becomes a pass
   and `--verbose` names the witness. Quote the summary line in the report.
4. **No new `opaque` definition just to get past a check.** `opaque` is
   honest when it stops the checker computing something it should only name
   (§6 below). It doesn't make anything true, but it changes what later
   proofs can see. Each new `opaque def` gets a comment saying why
   (as `games/rogue/src/Rogue/Random.sw:11–14` has for `lcg`), and a line in
   the report.
5. **Report "not proved" honestly.** Unfinished (`?`), proved only under an
   added hypothesis, proved for a different statement, or only tested: each
   is "Not proved", with what's missing. "Tested on the examples" is not
   proved. "No counterexample found" is not proved.
6. **Break the program once, and check the proofs fail.** Change a `<=` to
   `<`, or drop a step; the proofs about it should stop checking, often with
   a counterexample. Our lanes did this by hand on 17 days, for example
   aoc/NOTES-2024.md:1772–1774 ("Changing the program's `last <= target` to
   `last < target` makes `canMakeReaches` fail with a counterexample").
   Put the program back afterwards.

### Writing statements (Matt, 4 Nov 2026)

Statements are read by people deciding what was proved, so write them as
statements. Use the operators, not the prefix forms: `a ∧ b`, `a ∨ b`,
`¬p`, `a ↔ b`, `x ≠ y`, `∀ (x: T) => p`, `∃ (x: T) => p`, rather than
`And a b`, `Or a b`, `Not p`, `Iff a b`, `Not (x = y)` or `Exists (x => p)`.
They are the same terms (same hashes), so proofs that take them apart with
`Inl`, `Both` and so on don't change.

A `Bool` where a proposition is expected means `b = True`
(docs/syntax.md, "A `Bool` as a proposition"), so state a test's fact
bare: `(h: xs.any p)`, `isSmall m ∧ isSmall n`, `¬a`. State facts with
`∧`; write `(a && b) = True` only for a fact a program hands you and you
mean to `rewrite` with, since that is the term an `if a && b` or a
`match h: a && b` gives (D3486). Keep `= True` on a side of `=`, and write
`b = False` as it is. A `False` in a statement is the `Bool`, so a goal
`False` is really `False = True`, which has no proof; for a proposition
with no proof, write `Void`.

Tests and statements (docs/guide/10-proofs.md, "Tests and
propositions"): take a fact about a test apart with the patterns of the
statement it reads as (`| Both a b`, `| Inl a`, `| { low, high }` for a
record reading), take a part with `h.left`, and write `.read` where the
whole fact is wanted as its statement (`h.read`, `(h.read x m).right`).
Build a fact with the statement's constructors (`Both a b`, `Inr hb`, a
record literal). Don't write a helper that converts a test to its
statement, or a `= True ↔` lemma, where a pattern or `.read` does it; `auto`
and `cases` already use the test facts in scope as what they read as, and
apply a `∀` once. A fact about `x ∉ xs` used as a `Bool` (the right side of
`&&`, say) reads in two layers, `not` and then the list's decision, and `.read`
keeps reading while the result is a test fact, so one `.read` gives `x ∉ xs`
(not `Decidable.notSound (List.decMem x xs)`); a proof of `x ∉ xs` stands for
the fact as it is (`examples/accept/readings-list-not-member.sw`). Where a type is
expected it stops at the first layer that has it; where none is (a `rewrite`
rule, a `let`'s value) or it still has an unknown (an argument of a lemma with
an `[auto …]` dictionary) it gives the first layer alone (`examples/accept/readings-argument-layer.sw`). A new test with a statement of its own gets a
`@[reading]` theorem beside it.

Build, open and project `∃` and `∧` proofs with tuples (D3631,
docs/syntax.md, "Proof tuples"): `(7, big, square)` proves `∃ (n: Nat) =>
n > 2 ∧ n * n = 49`, one part per binder and per conjunct, and is the same
term as `Witness 7 (Both big square)`. Open a hypothesis or a lemma's result
with a pattern `let`, `let (n, _, square) := lemma xs`, rather than a
one-arm `match`: on an `∃` it is that `match`, and it refines the goal; on
a proof of `∧` or a record of proofs it is projections, which don't read
the goal and hypotheses back (much quicker in a goal about a large term,
SW-4629), and the `match` only where the rest needs the goal refined.
Use the same tuple in `match` arms, lambda parameters, clause lambdas and
arms; `_` skips a part, and a last part names the rest of the chain
(`(x, a, rest)` gives `rest: B ∧ C`). For one part of a `∧`, write
`h.left` or `h.right`; deeper than that, a pattern `let` with `_`s reads
better than `h.right.right.left`. Write `Witness` and `Both` only where a
function is wanted (`hs.map (Witness x)`). An `∃` tuple needs its goal
known, so give a `let` the type if nothing else does. Records stay records:
a proposition with named parts is opened with `{ seen, .. }`.

**How many facts a statement concludes** (D3782). Up to three facts that
belong together go in one statement, joined with `∧`: `k < n ∧ p (s.at k) ∧
∀ (j: Nat) => j < k → p (s.at j) = False`. A fact that stands on its own,
that a caller would want without the others, is a theorem of its own. Past
three facts that callers take separately, conclude a proposition record
instead, with a name for each fact (`Stream.FoundRepeat` in
`crates/elab/src/std/Stream/Stream.sw`):

```stitchwort
type Stream.FoundRepeat (a: Type) (s: Stream a) (n: Nat) (r: Stream.Repeat a): Prop = {
  firstBefore: r.first < r.again,
  withinBound: r.again < n,
  …
}

theorem Stream.findRepeatSome ∀ [auto ord: Ord a] (s: Stream a) (n: Nat) (r: Stream.Repeat a):
    s.findRepeat n = Some r → Stream.FoundRepeat a s n r := …
```

A `type` header takes the element type explicitly (`(a: Type)`), and callers
write `Stream.FoundRepeat a s n r`. Callers write `(Stream.findRepeatSome s n
r found).withinBound`, or `let { withinBound, same, .. } := …`, never
`h.right.right.left`; build one with a record literal (`{ firstBefore,
withinBound, … }` once the facts have those names, or `{ h | withinBound =
… }` from another), or with `byFacts`. A field that is a lambda needs
brackets in a record literal: `noEarlierRepeat = (x y h1 h2 => …)`. `auto`,
`arithmetic`, `byFacts`, `cases` and `search` see each field as they see each
side of an `∧`. The same holds for a definition of a proposition: past three
parts that proofs open separately, make it a record (`Stream.SeenOk`,
`Doc.Proofs.SoundParts`). Each field is a proof whose statement doesn't
mention the other fields; name the fields after what they say
(`withinBound`), not their position, and give the record a doc comment and
each field a line where its name isn't enough. A conclusion `∃ (x: T) => …`
stays an `∃`, opened by a tuple that names its parts.

A theorem puts every variable before the colon, as a parameter
(`theorem plusZero ∀ (n: Nat): n + 0 = n`), and a proof by cases is a `match`
on them: `theorem timesOne ∀ (n: Nat): n * 1 = n := match n with | Zero => …
| Succ k => …` (D3470). The `∀` right after the name is how a theorem's header
reads as "for all"; it is cosmetic (the same term and hash), `stitchwort fmt`
writes it on every theorem with explicit parameters, and it stays off a header
with only implicit ones (D3472). Premises the proof names are parameters too
(`(h: x < y)`), not a `→` after the colon (D3471). This is the house style
for theorems; a `def` keeps its arms and its `→`. `stitchwort sweep
theorem-binders` converts old-style theorems; `check` warns (`L-THEOREM-BINDERS`) on a theorem whose statement still starts with `∀` after the colon, and the editor's quick fix "Move ∀ variables before the colon" converts it. Likewise `L-FORALL-ARROW` on a statement written `(x: T) → P` for `∀ (x: T) => P` (D3462), with the quick fix "Write ∀ instead of ->".

Write "for all" as `∀` in a quantified hypothesis and where a quantifier is
part of the statement itself, after the colon: `(all: ∀ (x: a) => x ∈ xs →
p x)`, `theorem t (p: Nat → Prop): (∀ (n: Nat) => p n) → p 0` (D3458). It is
the same term as `(x: T) → p`, so it's applied and introduced as before
(`all x mem`, `n => …`). A function type that isn't a proposition stays an
arrow, `(n: Nat) → Vec Nat n`. Goals print a quantified proposition with `∀` too, including one whose
result is a hypothesis's predicate applied to arguments (`∀ (x: a) => p x`,
with `p: a → Prop`). Messages, which have no types for the variables, show
that as `(x: a) → p x`. Write an ability row's result type
without parentheses: `{Fail} List Nat`, not `{Fail} (List Nat)` (D2307).
After a row whose first ability starts lowercase (`{e}`, `{e, f}`) or an
empty row `{}`, keep the brackets around a result that starts with a section,
a prefix operator, `match`, `if`, `include` or the like (`{e} (.f)`,
`{e} (-x) * y`): without them the row reads as a record joined to what
follows. An application or an atom needs none (`{e} f x`), and a row that
starts with an ability (`{IO | e}`, `{Fail, e}`) never reads as a record.
Build and match lists with brackets: `[x, ..xs]` and `[a, b, ..rest]`,
not `Cons x xs` (D2324); `Cons` stays only where it's used as a function
(`t => Cons t rs`, `fold Cons`). A rest before an append and an append
around a bracketed list are the same term to the checker: they compute to the
same list, so a motive may rely on either form.

```stitchwort
theorem same (x: Nat) (xs ys: List Nat):
    [x, ..xs ++ ys] = [x, ..xs] ++ ys := byComputing
```

Values that a lemma's own hypotheses or result determine go in square
brackets, as implicit parameters, so no caller writes `_` for them (D2422).
`Bool.andRight` is stated `[a: Bool] [b: Bool] (h: (a ∧ b) = True): b = True`
and called `Bool.andRight settled`, not `Bool.andRight _ _ settled`: the
checker reads `a` and `b` off the type of `settled`. Keep a parameter
explicit when callers have to supply it:

- it is not fixed by a later explicit argument or by the expected type
  (`List.distinctRange a b`, whose statement only mentions them);
- it is a function or predicate the hypothesis's type can't recover, such as
  the `p` of `List.memFilter xs p x` (higher-order unification guesses wrong
  and the error shows up far from the call);
- the lemma is passed as a function value (`List.all2Weaken rowWritten`),
  since implicit parameters are filled in where the name is used and the
  value then no longer has the function type expected.

When one call does need a value of an implicit parameter, name it:
`Bool.andLeft [a := Set.contains a key] [b := Set.contains b key]
(rewrite … in held)`.

A chain `a && b && c` nests to the right, `a && (b && c)`, so `Bool.andLeft`
gives `a = True` and `Bool.andRight` gives `(b && c) = True`, not `b = True`.
To reach `b`, take the right part first: `Bool.andLeft (Bool.andRight held)`,
and `c` is `Bool.andRight (Bool.andRight held)`.

Two kinds of lemma keep their parameters and binder kinds, because the
compiler applies them itself. Congruence lemmas (`FCong`, `FCongMem`,
`FCongRange`) have the parameters of `F`: `rewrite` and `decreasing` check
that shape and build explicit applications (`Option.mapCong` stays
`(x: Option a) → (f1: a → b) → (f2: a → b) → …`). And a lemma that
`crates/elab/src/omega/` or `Decidable.elimEq`'s users build calls to
changes only together with the code that builds them.

### A statement that spells out a match

A theorem statement that spells out a `match` is checked as any `match` is,
with the theorem's parameters, including its hypotheses, in scope, so a
hypothesis that rules out one of the arms makes that arm `W-UNREACHABLE`
("this case can't happen: here `selected` is `None = Some value`"). It still
checks, but the warning is right: the arm can never be reached, and std's
`the_library_has_no_unreachable_arms` test fails on it. Hold the match in a
small helper definition, where no hypothesis is in scope, and state the
theorem about the helper (as `Parse.oneValue` does for `Parse.runsOneStep` in
`crates/elab/src/std/Parse/Runs.sw`):

```
-- warns W-UNREACHABLE on `| None`: `selected` rules that arm out
theorem selectedIsValue ∀ (chosen: Option Nat) (value: Nat) (selected: chosen = Some value):
    (match chosen with
      | Some value => value
      | None => 0) = value :=
  rewrite selected then byComputing

-- no warning: the match is in a definition, out of `selected`'s scope
def oneValue (chosen: Option Nat): Nat :=
  match chosen with
    | Some value => value
    | None => 0

theorem selectedIsValueViaHelper ∀ (chosen: Option Nat) (value: Nat) (selected: chosen = Some value):
    oneValue chosen = value :=
  rewrite selected then byComputing
```

A statement that spells out a Prop-valued `match` (`match t with | A => x = 1
| B => True`) can also fail with `E-AUTO-NONE` when `auto` needs a proof of
it: the match is checked where it is written, and the same match written again
is a different helper, so hold it in a helper definition and state the
theorem, its hypotheses and the lemmas about the helper, as above.

## 2. Workflow

1. **State it with `?` first, and read the goal.** Write the statement with
   `?` as its proof, then `stitchwort check`. The checker carries on past
   `?` and prints what goes there:

   ```
   theorem lengthAppend ∀ (xs: List Nat) (ys: List Nat): List.length (List.append xs ys) = List.length xs + List.length ys :=
     match xs with
       | Nil => byComputing
       | Cons x rest => ?
   ```

   ```
   [GOAL] Goal: in `lengthAppend`
      │                      ╰── ys: List Nat
      │                          x: Nat
      │                          rest: List Nat
      │                          ⊢ Succ (List.length (List.append rest ys)) = List.length rest + List.length ys + 1
   ```

   Goals are shown as written: a call stays a call until it can take a
   step at once, and then it is shown after that step. Here
   `List.length (List.append (Cons x rest) ys)` matches on its `Cons` at
   once, so it shows as `Succ (…)`, while `List.length rest` stays as it
   is (§3 says what `rewrite` and `match` search). A declaration with a `?` is
   unfinished, not wrong: later declarations can use it by its type, so you
   can state lemmas with `?`, use them in the main theorem, and prove them
   afterwards. But `check` fails while any `?` is open, and so does `audit`
   ([syntax.md](syntax.md#goals-)). `check --index -` gives the same goals
   as JSON.
2. **Search for counterexamples early**, before spending time on a proof:
   `stitchwort check --counterexamples --verbose NAMESPACE`. It tries up to
   10,000 inputs per theorem, proved or not. The verdicts, as printed
   (run on a scratch file):

   ```
     ✗ subAdd       counterexample: a = 0, b = 1
     ! vacuous      gave up: the hypotheses held in 0 of 10000 cases (if they contradict each other, the theorem is vacuous)
     ~ addSub       none in 10000 cases (sizes up to 98; evidence, not a proof)
     - sortedShort  gave up (hypotheses true in 526 of 10000 cases)
   searched 4 theorems for counterexamples: 1 false, 1 with none found, 2 gave up (1 with the hypotheses true in no case), 0 inconclusive, 0 not applicable
   ```

   - `✗` **counterexample**: the statement is false. Fix the statement (or
     the program), not the proof.
   - `!` **hypotheses held in no case**: `theorem vacuous (n: Nat) (h: n + 1 = 0): n = 42 := arithmetic`
     checks, and proves nothing. Printed even without `--verbose` when the
     proof checked. Narrow hypotheses (a list of exactly 50 elements) can
     also hold in no case; read the statement and say which it is.
   - `~` **none found**: evidence, not proof. **Weak evidence** is a `~`
     whose hypotheses held only for small inputs, and it can hide a false
     statement. This one is false (an increasing list of 6 elements), yet
     the search found nothing (`examples/goals/counterexample-weak-evidence.sw`):

     ```
       ~ shortIncreasing  none in 10000 cases (evidence, not a proof), but the hypotheses held only for inputs of up to 5 constructors of the 40 made: weak evidence, unless they allow no larger ones
     ```

   - `-` **gave up** (the hypotheses held in under 1 case in 10),
     **inconclusive** (out of steps), **not applicable** (a function
     parameter, an indexed type, `Exists`, …): the search says nothing
     either way.

   A failing proof, or a `?`, also gets a counterexample note when the
   search finds one ("this statement is false; a counterexample: …").
3. **Small lemmas.** A lemma over any `keep` function, then instantiated,
   checks where the same fact about the real, large function blows up
   (aoc/NOTES-2024.md:1497–1500). A lemma stated for any list that has a
   property, instantiated once at the end, avoided a 130,321-element list
   being computed (aoc/NOTES-2024.md:7290–7298). One fact per lemma also
   makes `arithmetic [lemma …]` and `cases then t` easy to feed.
4. **`stitchwort test` for programs.** Tests are run-time checks of closed
   `Bool` expressions, not proofs. Use them for parsers, examples and the
   puzzle answers; prove the rest. Results are cached; `--no-cache` runs
   them again.
5. **The check cache.** `check`, `test` and `run` reuse checked
   namespaces from `.stitchwort/cache` in the project folder, keyed by the
   source, its dependencies and the compiler. A namespace is the name on the
   file's `namespace` line, not its path: `tools/fmt/src/Syntax/LexProofs.sw`
   declares `namespace Syntax.LexProofs`, so that file is checked as
   `check Syntax.LexProofs`; find the line with
   `grep -m1 '^namespace' FILE`. A warm check of a proof
   namespace takes about 0.25 s, a cold one seconds (agentic-proving.md §6).
   Hits are trusted without the kernel checking them again
   ([check-cache.md](proposals/check-cache.md), stage 3). Within a
   namespace that changed, each theorem's proof, and each definition, data
   type, instance and test, is reused on its own when nothing it read
   changed (the definitions, lemmas, names and instances it looked at), so
   editing a definition re-checks only what read it, wherever that is.
   Statements are always checked again. Use `--no-cache`
   to time a check, and if you suspect a stale answer.
   **After an update to Stitchwort** every entry is a miss for a plain
   `check`: the new build hasn't checked anything yet. `check --carry-over`
   also uses the earlier build's entries from the same source, when the
   update left the kernel side (`crates/core`) alone, and its last line
   says how many namespaces were carried over. Quote that line in a
   report: the kernel accepted those proofs, but the new elaborator hasn't
   confirmed the statements still read the same. Lanes that change the
   compiler don't use it. `STITCHWORT_CARRY_OVER=1` does the same, but
   only in a terminal, so agents pass the flag. The editor always carries
   over, and shows a message saying how much
   ([check-cache-across-updates.md](proposals/check-cache-across-updates.md)).
   **Editing a namespace many others import.** A change in `Fmt`
   (`tools/fmt/src/Fmt/Meaning.sw`) makes the next check recheck every
   namespace that depends on it: the whole `tools/fmt` project took 5:18
   after that edit (19 Nov 2026; 5:27 from an almost empty cache, so about
   six minutes), while the round after is fast again (2.5 s). Plan edits to
   such roots together, not one at a time.
   **The loop for one theorem in a big namespace (SW-4197).** The cache is
   per namespace, so editing any theorem makes `check NAMESPACE` check the
   whole namespace again. Measured with a release build, warm (tools/fmt,
   19 Nov 2026): a one-line edit in `Syntax.ReadBackHungApp` (7 theorems,
   661 lines) costs 14 to 15 s to `check`; `check --only
   Syntax.ReadBackHungApp.appAnyHung` costs 1.8 to 5 s for the theorem
   alone, about 1.4 s of it loading the namespace's 17 dependencies from
   the cache. On a cold cache it still loads and checks that whole
   dependency closure, so the first run can take 30 s or more (74 s for
   `appAnyHung`, 19 Nov 2026). A warm, unedited check is 0.6 to 0.9 s. So
   while editing a theorem, run `stitchwort check --only NAMESPACE.theorem` (the output
   says how many theorems were NOT checked), and run the plain `check
   NAMESPACE` once at the end (and before the report), since only that
   checks every theorem. Two limits: `--only` checks the theorems it
   names and those they use, so it doesn't see what a later theorem in
   the file breaks; and after editing a namespace, checking a namespace
   that uses it (`--only Down.thm`) still checks the edited one in full
   (22 s for `ReadBackHungFull` after an edit in `ReadBackHungApp`),
   because only the namespaces you name are pruned. Naming the edited one
   too (`check --only Down.thm Up`) prunes both, but saves nothing when
   `Down.thm` needs all of `Up`'s theorems (it did, 23 s). Edit and check
   the theorem in its own namespace, and check downstream ones at the end.
6. **Work in a scratch file** for experiments (a lemma's shape, an error you
   don't understand), outside the repo or in the scratchpad, checked with
   `stitchwort check file.sw` (file mode: only `Std` is visible).
7. **Comment sparingly, with one exception: the proof idea** (D3657, Matt,
   16 Nov 2026). A theorem's statement is usually its doc: give it a `--|`
   doc only to say which part of the spec it covers or why a hypothesis is
   needed. Inside a proof, a `--` note is for what the proof can't show, such
   as why a lemma is stated more generally or why a definition is `opaque`
   (§1, rule 4). Don't narrate the steps
   ([syntax.md](syntax.md#what-to-write)). The exception: a theorem whose
   proof runs over about 15 lines ends its doc with the **proof idea**, one
   or two sentences naming the induction, the key lemma or the invariant
   (a sketch of the shape, not a real theorem):

   ```
   --| The first row of the region after reading the bits is their value: by
   --| induction on the bits, where each letter halves the region and the
   --| first row gains the bit's value.
   theorem regionFirstRow …
   ```

   A proof is hard to make read as itself; the idea says which proof it is,
   so a reader can follow the detail, and a repair can check that the plan
   still holds. It names the plan, not the steps: "by induction on `xs`;
   the cons case uses `lengthAppend`" is an idea, "rewrite with `addComm`,
   then …" is narration.
8. **State, don't chain** (D3656, Matt, 16 Nov 2026). Every fact a proof
   passes through should be on the page where a reader, or an agent
   repairing the proof, can see it. Two parts:
   - A chain of two or more equalities (or `↔`s) is a `calc`, one line per
     step, not `Eq.trans a (Eq.trans b c)`, `Iff.trans h (Iff.trans k l)` or
     `(a.trans b).trans c`. `check` warns
     (`L-PROOF-CHAIN`) on `trans` nested two deep, however it is laid out, and the fix is
     the `calc`: the intermediate terms are the ones the nest left out. A
     single `Eq.trans a b` is fine.
   - A `rewrite` run of more than about three rules, or one whose result a
     later step depends on, passes through a typed `let` (or an ascription)
     that states the fact reached: `let reached: a + b = b + a := rewrite …`,
     then the rest. A change to a rule then breaks at the stated fact, with
     a goal to compare, not three steps later.

   Existing proofs move over when they are next touched, not in a sweep.
9. **Name or leave out a lemma's arguments** (extends D2367 to proofs). An
   argument that unification fixes is `_`, or implicit in the lemma's
   statement: `Nat.addComm _ b`, not the whole term again. A lemma call with
   more than about four arguments left explicit names them,
   `lemma (tree := later) (rest := k) h`, so a reordered parameter
   fails at its name, and a reader can tell which argument is which.

## 3. Tools, and when each fits

Import what you use: std's theorems live in namespaces that need an import
(`import Std (Nat)` for `Nat.modLt`; without it, `E-UNKNOWN-NAME` says so).

| Goal | Tool |
|---|---|
| Both sides compute to the same value, or the goal computes to `Unit` | `byComputing` |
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

- **`byWalking [lemmas] then t`** writes the `givesThen`/`givesDone`/`givesWeaken`
  chain for a statement about a parser, following its code: a lemma per call,
  a `match` where the code splits, the post at each value (docs/syntax.md,
  `byWalking`). Use it where the hand chain would only restate the code: one
  lemma per call, the same leaf proof at every value (give it as `then t`,
  naming the walk's binders: `first`, `firstFacts`, `nextValueFacts`).
  Register a function's lemma with `@[walk]` where every walk should use it,
  The walk reads the continuation off the code, so it needs no
  `[j := …]`-style lemma (`readsAtAfterLeft`): it binds with the family's
  own bind lemma (`readsAtThen`). An operation performed directly
  (`Parse.mark()`, or `Parse.mark().left + 1` as a fuel) is a call like any
  other: std's mark lemmas (`Parse.givesMark`, `readsMark`,
  `readsAtMarkHere`, `followsMark`) are `@[walk]`, and a lemma about an
  operation can be registered too. A call whose arguments make it compute
  at once (`blockLines (Succ here.left) …`, `downFrom 5 3`) still takes
  its function's lemma.
  A `byWalking` inside a `match` of its own (a `match more with` in the
  proof, whatever its depth) starts from a goal whose code the match has
  already stepped, so a call shows as the operation it performs
  (`Parse.next …`, not `look()`): the `@[walk]` lemma about the function
  still fits it, and the theorem's own recursive call is found from its
  statement (`examples/accept/walk-nested-match.sw`).
  Where two leaves need different proofs, run
  `stitchwort check --expand-walk` and edit the chain it writes (or add
  `--stdout` to print it, leaving the file alone); keep the
  walk only where it is shorter than the chain.
  A two-run statement (`Parse.Follows`) is walked in lockstep: the walk
  needs no `followsThenEq`, since it rewrites values the lemma says are
  equal itself, and a lemma's premise about a function the call passes on
  (`endsFollow` for `tupleEnds inner`) is walked or taken from the
  brackets. It stops where the two runs' code differs in shape. It can't
  line up two runs whose calls get values that are related but not equal,
  such as `Parse.mark()`'s alike marks feeding a fuel (`followsListItems`,
  `followsAtomAfter`): keep those by hand.
  A call nested in an argument (`let y := f (g ())`, `size (look()) + 1`)
  needs no lemma for the nesting: the walk reads it as `let x := g ();
  let y := f x`, writing `givesThen (givesThen … (x xFacts => …)) (y
  yFacts => yFacts)`; only `Parse.ReadsAt`, whose bind lemma has a fact
  about the mark too, still stops there.
  Where a call's lemma doesn't fit as it is and the walk weakens it, the
  error is the weakening's; `STITCHWORT_WALK_TRACE=1` prints the direct
  fit's own error on standard error ("direct fit failed: …"), with the goal.
- **`match reify (() => helper args) with`** splits on what a call did, not
  on how the helper decides it. Use it when the goal runs a helper whose
  row is closed (`{Throw Refusal}`, `{Fail}`, `{State Nat, Fail}`) inside
  something larger, under whatever handlers, and `cases` wanders into the
  helper's body (the characters of a text it tests, the `match` its
  `let … else` became). One clause for finishing and one for each
  operation of the row, written as a handler's; in each, every such call
  in the goal, and in the hypotheses, is what it did, and the rest
  computes, so `cases` or `byComputing` finishes the clause:

  ```
  theorem refusedVisitsDontCount ∀ (count: Nat) (token: Option Text) (refusal: Refusal)
      (refused: (visit count token).snd = Err refusal):
      (visit count token).fst = count :=
    match reify (() => caller token) with
      | return name => cases
      | Throw.raise thrown, _ => byComputing
  ```

  (`docs/guide/examples/proofs.sw`, `reify-helper`, checked with the
  guide; three theorems about a service this way are in
  `docs/proposals/proving-through-handlers/`.) Nothing is proved about the
  helper first and the helper isn't changed: its row is the fact. For a
  helper that can only stop (`{Throw e}`, `{Fail}`) the law
  `Throw.isItsResult t: t () = Result.orThrow (Throw.toResult t)`
  (`Fail.isItsResult` likewise) says the same as an equation, so `rewrite
  Throw.isItsResult (() => caller token)` turns the call into its result
  and a `match` on `Throw.toResult (() => caller token)` splits it; use
  `match reify` when a hypothesis mentions the call too, or rewrite the
  hypothesis as well (`rewrite … at h then`); the `match` on the result
  then refines `h` in each alternative, named among the scrutinees or
  not. **It splits on the first operation only.** That is
  everything for a helper that can only stop. A helper that is answered
  and goes on (it reads the state, then decides) needs the handler's
  sequencing law, as `State.runThen` is for `State.run`; and an open row
  (`{Fail | e}`) is refused, `E-REIFY`.
- **`byComputing`** proves `a = b` only when both sides compute to the same value,
  and a goal that computes to `Unit` (an arm of a `Prop`-valued definition).
  `+` recurses on its first argument, so `1 + c` computes to `Succ c` and
  `c + 1` doesn't (aoc/NOTES-2024.md:824–836). A goal stuck on a variable
  needs a `match`, `cases` or a lemma.
- **`cases`** proves what holds because every case works out. At each case
  it does three things, in order (docs/proposals/cases-closing.md §4):
  1. **Opens the facts**, with no branching. Every hypothesis is a fact,
     named or not. A conjunction, a record of proofs or a test fact
     (`(a && b) = True`) gives its parts; `∃ x => P x` gives a witness `x✝`
     (a name you can't write) and `P x✝`; `Some x = Some y` gives `x = y`,
     and an equation with a variable side replaces the variable (`f x = f y`
     needs no `rewrite`).
  2. **Splits**, only where nothing closes the case: an `A ∨ B` fact; what the goal is
     stuck on (a variable or call of a type with two or more constructors,
     innermost first); what a fact waits for (`connects: Connects shape d`
     splits `shape`, `d.opposite = d` splits `d`); then a recursive
     value once (the last resort) and a goal variable (the fallback).
  3. **Closes**, before each split: computation; a contradiction (two
     constructors, `e = True` beside `e = False`, or a fact with no
     variables that its decision procedure says is false); a fact of the
     goal's type; `then t`; the pair of proofs for a conjunction; `x = Some v`
     beside a fact it makes false, such as `x.isNone = True`; `arithmetic`;
     the goal's own decision procedure; an implication applied once to a
     fact that is its premise. A goal `A ↔ B` is its two directions, each
     `cases` under its hypothesis; `A ∨ B` takes the first side a closer
     proves; a `Π` goal has its binders introduced.

  What it never does, and what to write instead: use a lemma it wasn't
  given (`cases then byFacts [lemma]`); choose a witness for an `∃` goal
  (`(w, cases)`); unfold what doesn't compute, an opaque definition or one
  stuck on a list (`rewrite f.unfold at h then cases`); do induction, or
  split a recursive value twice (recursion, `match induct`); chain
  implications or apply a `∀` fact (`byFacts`); rewrite with an equation with
  no variable side (`rewrite h then cases`). It puts one known value into
  one fact, so `f x = Red`, `x = None` and `f None = Blue` stay open together
  (`rewrite` the second at the first).

  `cases x, y then t` splits only what it names, in turn (`cases shape,
  connects`: `connects` is an `∨` once `shape` is split), then `t` and the
  closers; it is the way past `E-CASES-BUDGET` when plain `cases` splits
  what the proof doesn't need. At most **64 cases** (256 on the second
  try) or 20 million evaluation steps. A failure shows the path in your
  words, the hypotheses, and a note for each fact it couldn't use and why.
  In `cases then …`, a constructor's fields are hygienic (`record✝`):
  `match` first to name them. Examples: `examples/accept/cases-*.sw`.
- **`arithmetic`** proves `<=`, `<`, `=` on `Nat` and `Int` (and contradictions)
  from every arithmetic fact in scope: parameters, pattern variables, a
  plain `if`'s condition and a `match`'s equation in a `decreasing`
  definition (neither needs a name), and `let`s; and, when those aren't
  enough, from the proof fields of the records in scope (`weight.ok` of a
  `weight: Weight`, `n.fits` of a `SafeNat`), so don't write `let ok :=
  weight.ok` or `arithmetic [weight.ok]` for it. `<`, `≤`, `=` and `≠`
  between two `Date`s, `Instant`s, `Duration`s or values of any type with
  one field, a number, are read as the same between the numbers, so don't
  turn them into numbers by hand with `Date.lessIsDays`. Pass other facts as
  `arithmetic [lemma a b]`. It knows `-`, `max`, `min`, multiplication by a literal, and `x / k`
  by a literal only by its two bounds (`(x / k) * k ≤ x ≤ (x / k) * k + k -
  1`), with `x % k` as what is left; so it proves that a multiple of the
  divisor doesn't matter to a remainder, `(y + 400) % 4 = y % 4` and
  `(y + j * 4) % 4 = y % 4`, and moves the quotient, `(y + 400) / 4 = y / 4
  + 100`, on `Nat` and `Int`. `x * y`, `List.length xs` and calls are atoms
  it knows nothing about. In a `match`'s catch-all arm it knows the value is
  none of the numbers above (`| 10 => … | _ => arithmetic` has `month ≠ 10`).
  A fact `¬(p ∧ q)` of two comparisons is `¬p ∨ ¬q`, at the price of a second
  check of the definition (SW-8752).
  It reads a hypothesis `x ∈ a ..< b` (or `..=`) as `a ≤ x` and
  `x < b`, and proves such a goal from the bounds. A membership in a list
  written out is one case per element, each with the element on the left:
  `q ∈ [x]` unfolds to `x = q`, not `q = x`. Its failure
  message's model "may not be a real counterexample". Division is total
  (`x / 0 = 0`, `x % 0 = x`, as in Lean), so `Nat.divModEq` and most
  remainder lemmas (`Nat.modMod`, `Nat.modAddMul`, `Nat.mulModMod`) hold for
  every divisor and take no hypothesis; the few that are false at 0
  (`Nat.modLess`, `Nat.modLt`, `Nat.divAddMul`, `Int.modNatLt`) ask for
  `d ≠ 0`.
- **`auto`** isn't a proof term: it is the compiler filling an `[auto h: P]`
  argument, from evidence given by name, a hypothesis in scope of exactly
  that type, or a decision procedure (DESIGN.md "`auto` and `Decidable`").
  Its search stops after 8 levels of nested decisions; past that, pass the
  proof (`d.sound byComputing`), as the roguelike did for its 7th key
  (games/rogue/PROOFS.md:192). An `if h: …` puts `h` in scope for `auto`.
- **A decision is a record**, `{ holds: Bool, sound: holds = True → p,
  complete: p → holds = True }` (D3483, SW-2746). Build one test first,
  `{ holds = Nat.equal m n, sound = …, complete = … }`, so that `==`
  computes to the test, or with `Decidable.yes h` and `Decidable.no r`
  (`import Std (Decidable)`). To split on one, write `if h: p then … else
  …`: `h` is the proof of `p` in the first branch and its refutation in the
  second, and nothing in the goal is rewritten. To refine a goal or
  hypothesis that has an `if` on `p`, match on the test: `match e: x < y
  with | True => … | False => …`, where `e` is the proof in the `True` arm.
  A hypothesis `e: (x == y) = False` becomes `x ≠ y` with
  `DecEq.soundFalse x y e` (or `Decidable.refute d e`), and `e: … = True`
  becomes `x = y` with `DecEq.sound e` (or `d.sound e`). `d.holds` is the
  `Bool` a decision stands for. A goal that holds the decision itself (the
  `if h:` of a program whose branch uses `h`) splits by a `match` on the
  record, `| { holds = True, sound = s, complete = _ } => … s byComputing …`, or,
  when that is refused (`E-MATCH-MOTIVE`: the decision computes to its
  fields), by a `match` on what its test waits for (`match h: cave.height
  with | Zero | Succ _`; `aoc/src/Aoc/Year2021/Day15/Proofs/Levels.sw`).
  Where `p` is known, `rewrite` with its proof goes to the `if h: p`'s first
  branch, and `cases` splits on the test, also where the branch uses `h`
  (`examples/accept/rewrite-if-branch-uses-proof.sw`).
  Inside a `decreasing` function's `if h:`, `match induct (f args)` splits
  along the function's cases, `| eqIfTrue … | eqIfFalse …`
  (`aoc/src/Aoc/Year2026/Day08/Proofs/Correct.sw`, `Seed.letterAtInside`).
- **Make a lemma's parameter `[auto …]` when every caller has the fact in
  scope.** A lemma used only where a fact is already known (an `if`
  condition, say) takes it as `[auto outside: ¬(position < seedLength)]`, so
  program call sites stay clean: `sourceBelow seed.letters.length position
  seed.long`, with no proof argument, in Day 8's `Seed.letterAt`. Program
  code that reads well is worth some cost to the proof (Matt's preference,
  SW-6484).
- **`byDecision`** (`import Std (byDecision)`) is Lean's `by decide`: it
  proves a closed proposition by running its decision procedure. False is
  `E-AUTO-FALSE`; stuck on a variable is `E-AUTO-STUCK`, so split the
  variable with `cases` or use `Finite.check`.
- **`Finite.check p byComputing x`** proves `p x = True` for every `x` of a finite
  type by computing `p` on each value of `Finite.all`. Put several variables
  in one record or pair. It is the way past `cases`' 64 cases: 2^10 values
  take about 0.1 s, 2^16 about 12 s (`examples/accept/finite-check.sw`).
  Data types without recursion or `Nat` fields get `Finite` derived.
- **Deciding a fact over a finite type by computation.** A fact about every
  constructor of a type like the formatter's `Tok` (about 60) is one
  `Finite.check`, not a lemma per constructor or a 60-arm `match`. Write the
  fact as a `Bool` that is true when the hypotheses fail or the conclusion
  holds, check it, then rewrite the hypotheses into the result:

      theorem within1Not ∀ (kind other: Tok) (without: other.within1 = False) (within: kind.within1 = True):
          (kind == other) = False :=
        let checked := Finite.check (((kind, other)) => !kind.within1 || other.within1 || !(kind == other)) byComputing (kind, other)
        Bool.notTrue (kind == other) (rewrite within, without at checked then checked)

  This one lemma (`Syntax.SettleProofs.within1Not`, 3,600 pairs) replaced
  three, one per excluded kind; each use passes the excluded constructor and
  `byComputing` for `without`. Prefer a parameter (`other`) over a lemma per
  constructor, and put several variables in one pair.
- **`rewrite repeatedly [rules]`** (docs/syntax.md, "`rewrite repeatedly`")
  is for a goal that needs the same few lemmas in several places, in an
  order you would otherwise work out by hand: `List.appendAssoc` and
  `List.filterAppend` across a list of pieces, or a printer lemma and the
  recursive call in each arm. Reach for `byComputing` first (what computes
  needs no rule), then one `rewrite` where one step does it, then
  `rewrite repeatedly`. List lemmas with their arguments left open, unless
  `match` or `cases` has computed the goal past the lemma's left side as
  written: then give the arguments (`wordsSnoc comment [" ", ..out]`), or the
  search compares by computing, which is slow for large terms and may not
  find it. A rule that fits its own result (`Nat.addComm`) is refused; use
  `algebra`. What is left closes by computing, a hypothesis or a part of
  one, or as a conjunction of parts that each close so: `True = True ∧ ("("
  == "(" && True) = True` needs no `then cases`. After `then`, state what is left (`then (t: P)`) or close with
  `arithmetic` or `cases` (W-REWRITE-REPEATEDLY-UNSTATED).
- **`rewrite p then t`** replaces `p`'s left side by its right side in the
  goal and checks `t` against the result; `rewrite <- p`, `rewrite p at h`.
  It needs a known goal (`E-REWRITE-NO-GOAL` otherwise). It replaces every
  occurrence of the first instance it matches. It looks for the left side
  in the goal *as written* first (the form goals are printed in, calls kept,
  so `rewrite isSafeCorrect _` finds `isSafe { levels = xs }` and the next
  goal keeps `isSafe`), and uses that when no copy of the left side is
  left hidden inside a call. When the left side is only inside a call, it
  next unfolds just the calls on the path to it and keeps the rest folded
  (`Parse.Follows` around a parser stays `Parse.Follows`, and only that
  parser is opened), under the same check. Otherwise it looks in the
  goal *as it computes*, so a rule can still rewrite inside a definition.
  When both find nothing, a call the goal shows that steps at once (an
  argument is known: `(printer.write " ").words`) is still found, with the
  rule's open arguments solved from the call's. Arithmetic the goal already
  unfolded is not there to find (8 items in agentic-proving.md §5 E). Give
  the rule its arguments when you can (§6). Inside a function argument it
  goes through the call's congruence lemma (`List.mapCong`, …). A rule for
  `/` also rewrites the `/` inside `x % 2`, since `%` computes to
  `x - x / 2 * 2`: rewrite the `%` rule first (SW-976 item 4, AoC 2021
  day 16 notes).
- **`match e:` and `cases`** look for `e` the same way: in the goal and
  the hypotheses *as written* first, comparing up to computation, so
  `xs.map (f a)` finds the goal's `xs.map (y => f a y)` and the arms keep
  the goal's calls (`double a`, not `a + a`). When `e` is only inside a
  call, they next unfold just the calls on the path to it, so the arms keep
  the rest of the goal folded (`examples/accept/match-partial-unfold.sw`).
  They keep either only when it
  replaces everything the search *as it computes* would; otherwise (a copy
  of `e` inside a definition the goal mentions, or an `e` that computes
  to a constructor) they replace what that search finds, and the arms'
  goals hold no calls (`examples/accept/match-as-written.sw`).
- **`calc`** chains steps `_ = e := proof`, `_ <= e`, `_ < e`, or `_ ↔ q`
  between propositions; a step with no proof is `byComputing`. Use it when `rewrite` picks the wrong occurrence, or
  to say exactly which form you want.
- **Induction is recursion.** A theorem that calls itself on a smaller
  argument is a proof by induction; the recursive call is the induction
  hypothesis. For other measures, `decreasing e` (or `decreasing (m1, m2)`)
  after the type: each recursive call needs a proof that the measure went
  down, from `auto` (a guard `if next < n` in scope) or `[decreasing :=
  proof]`. `f.unfold x` is a `decreasing` definition's own equation, for
  `rewrite f.unfold x then …`; on unknown arguments `f x` doesn't unfold by
  itself.
- **`match induct (f args) with`: induction along a function.** When a
  proof about `f` recurses the way `f` does, start with `match induct` on
  the call instead of re-splitting `f`'s scrutinees by hand: `f`'s
  generated principle `f.induct` has one case per branch of `f`, and the
  goal is the one the call unfolds to. Each alternative is named for its
  case (`eq1`, `eq2`, and `eq2IfTrue`/`eq2IfFalse` where the arm's body is
  an `if`), and binds the case's variables, then its hypotheses (the
  guards and conditions), then its induction hypotheses, in order; `_`
  ignores one. All cases are required, in any order. Cases with one proof
  share an arm, `| eq2IfTrue p x xs h ih | eq2IfFalse p x xs h ih => …`,
  checked once per case like any or-pattern (every case binds the same
  names; `_` for one it lacks). The call may be by dot, `match induct
  xs.f a with`. Start from `match induct (f args) with ?`, which lists
  each case with its binders and goal. It works on std's
  functions too, with no `f.induct` named elsewhere in the file.
  `stitchwort doc f` lists `f.induct` and its cases. For
  `List.dropWhile xs p` (a `def` on `xs` with an `if p x` in its second
  arm):

  ```
  theorem dropWhileLength ∀ (p: Nat → Bool) (xs: List Nat):
      List.length (List.dropWhile xs p) ≤ List.length xs :=
    match induct (List.dropWhile xs p) with
      | eq1 _ => arithmetic
      | eq2IfTrue p x xs h ih => arithmetic
      | eq2IfFalse p x xs h => arithmetic
  ```

  The first case binds `p`, the second `p x xs`, the condition `h`, and
  the induction hypothesis `ih`. A body that starts with `let next <- e`
  on an `Option` or `Result` splits there too: cases `eqContinues…` (with
  `next` and `isSome: e = Some next`, the rest's splits below) and
  `eqStops` (`isNone: e = None`; on `Result`, `err` and `isErr: e = Err
  err`), `examples/accept/function-induct-bind.sw`. Reach for it whenever you would write a
  `match` on `f`'s scrutinees plus a guard or step lemma to say what `f`
  does in each case (`examples/accept/match-induct-std.sw`,
  `examples/accept/match-induct.sw`). A recursive call inside a `match`
  that isn't `f`'s last step (`c && (match step owed x with | Some still
  => f still rest | …)`) gets an `ih` under that alternative, with its
  equation as a premise: `ih: (still: Nat) → step owed x = Some still →
  …`; in the proof, `match hs: step owed x with` and pass `ih still
  byComputing` (the alternative refines the premise to `Some still = Some
  still`), `examples/accept/function-induct-nontail-match.sw`. An arm below a
  guarded arm whose patterns take only some of its values (G1, D3697)
  keeps one case, whose hypothesis is the one its equation takes: wherever
  the guarded arm's patterns match, its condition is false. For
  `| [comma, closer, ..after] if isComma comma && … => … | [leaf, ..after]
  => …`, case `eq3` binds `notArm2: ∀ (closer: Kind) (after1: List Kind)
  => after = [closer, ..after1] → (isComma leaf && …) = False`: a guard
  written as a `Bool` is stated `c = True` in its own case and `c = False`
  below, `&&` unsplit (`guard.read` gives the `∧`), and one written as a
  proposition (`if x = y`, `if n ≠ 3`, `if h: P`) as `P` and `¬P` (D3699;
  `if h: b = True` fails as `b = False`; a `&&` guard whose proof the arm
  uses, `if i < n && 0 < i => xs.getLt i`, is a `Bool` too, `(i < n && 0 <
  i) = True`, its `.read` the `∧`).
  A proof that doesn't need it ignores it, or passes it whole to a lemma
  stated the way `f.eq3` states it; one that needs the next value splits
  `after` and applies it, the equation by `byComputing`, which gives the
  `= False` fact to `rewrite` with:

  ```
  | eq3 b leaf after notArm2 ih =>
    match after with
      | [] => byComputing
      | [closer, ..after1] => rewrite notArm2 closer after1 byComputing then ih
  ```

  Several guarded arms above one arm give it one such hypothesis each,
  never more cases (`examples/accept/match-induct-guarded-overlap.sw`,
  `match-induct-guarded-overlap-several.sw`). The same holds for a guarded
  alternative of a `match` on an expression (`match f rest with | [y,
  ..more] if x == y => … | kept => …`): the catch-all's case binds
  `notAlt1: ∀ (y: Nat) (more: List Nat) => f rest = [y, ..more] → (x ==
  y) = False`; to use it, `match hs: f rest with` and pass `notAlt1 y
  more byComputing` (`examples/accept/function-induct-guarded-catchall.sw`,
  `match-induct-guarded-alternative.sw`). A guard written as a
  proposition there gives no `f.induct` yet.
- **Arms have equations.** Every `def` with arms gets `f.eq1`, `f.eq2`, …
  (one for each arm, in the order written): the call on that arm's patterns
  equals its body. An arm an earlier arm overlaps takes a hypothesis for
  each overlap (`notArm1: x ≠ 3`). `stitchwort doc f` lists them, with `[stuck]` on the ones
  to use and the reason for any it couldn't make. Prefer one to `f.unfold`
  plus a hand-written `match`, or to a helper lemma that restates a step.
  They help where `f`'s call is stuck: on a variable (`rewrite f.eq3 x h1 h2
  in …`, the hypotheses proved by `omega` or `rfl`), and in `decreasing` and
  `opaque` definitions. A call with constructors already computes, so
  `rewrite f.eq2 then …` there is `E-REWRITE-NOTHING`: let `byComputing` or `cases`
  compute it. Adding an arm renumbers the ones after it, and a name that no
  longer exists is `E-UNKNOWN-NAME` pointing at `doc`.
- **Nested types**: for `type Packet = | Number (value: Nat) | Packets (items: List Packet)`,
  the compiler generates `Packet.size`, `Packet.induct` (the `Packets` case
  gets `List.All motive items`) and `Packet.inductMem` (every member `q`
  with `List.Mem q items`). `decreasing Packet.size p` with `items.attach`
  makes recursion through the list need no proof
  (`examples/accept/nested-data-induction.sw`).
- **Hypotheses are ordinary values.** Pass them on, take them apart with
  a tuple pattern (`let (x, a, b) := h`), `match`, `.left`, `.right`;
  `Void.impossible` from a contradiction.

### Finishing small proofs

Before writing a hand-built term (`Bool.andIntro`, `Bool.andLeft`, a tuple of
`Both`s, a `match` whose arms only repeat), try the shorter finisher. This is
what SW-4472's `cases` and `rewrite repeatedly` close today (SW-4473's pilot in
`tools/fmt/src/Syntax/ParseWalk.sw` and `Fmt/JoinProofs.sw`; probes in
`dev/patches/SW-4242-closer-probes.patch`).

| The goal | Use | Instead of |
|---|---|---|
| A conjunction, or `(a && b) = True`, whose parts follow from facts you hold by rewriting | `rewrite repeatedly [h1, h2, …]` | `(Both a b, Both c d, …)`, `Bool.andIntro` |
| Every case of a small finite type closes the same way, or by a hypothesis | `cases` | a `match` of arms that repeat, ending `(Bool.falseNotTrue h).impossible` |
| A case two of your facts contradict, or an `∨` fact whose sides each give the goal (`match is: e with \| False => byComputing \| True => (Bool.falseNotTrue (Eq.trans h.flipped g)).impossible`, or `\| Inl same \| Inr same` arms) | `cases` (SW-6767's pilot: `unplacedTokens`, `andLevels`) | the `match`, one `cases` for each |
| The same, but `cases` splits something else and runs out of cases | `cases x then t` | a `match x, h with` whose arms are closers and one term |
| A hypothesis `A ∨ B`, each side giving the same proof by `rewrite` | `match h with \| Inl is \| Inr is => rewrite is` | one lemma per side and an arm calling each |
| An argument the goal or another argument fixes | `_` | spelling out a long type or term |

- **`rewrite repeatedly [hs]` for a conjunction built of parts.** Name the
  hypotheses that say what each part is; it rewrites with each and closes the
  conjunction part by part (SW-4472). Before and after, from `parenParsed`:

  ```
  (shaped, Both (Text.beqOfEq open.text "(" openText)
    (Both (Text.beqOfEq close.text ")" closeText) lexical), byComputing)
  ```
  ```
  rewrite repeatedly [openText, closeText, shaped, lexical]
  ```

  `tupleParsed`, `listParsed`, `itemsParsed` and `argsParsed` went the same
  way. It warns (`L-REWRITE-UNUSED`) about a hypothesis it never
  applied, so a list that is too long says so; a part that isn't a rewrite
  (`18 <= level`, an arithmetic fact) stays a hand term in a tuple beside it.
- **`cases` for a split whose arms say the same thing.** When the hand proof
  is `match x, h with` and every arm is `byComputing`, a hypothesis, or the
  absurd `(Bool.falseNotTrue h).impossible`, `cases` splits what the goal is
  stuck on and closes each case. `endedWeaker`, whose arms are the cases of
  an `Ended` and an implication, is the whole proof:

  ```
  match edge, ended with
    | Plain None, _ => byComputing
    | Plain (Some word), token => token
    | Waiting None, waits => implies waits
    | Waiting (Some word), (waits, token) => (implies waits, token)
  ```
  ```
  cases
  ```

  It applies the implication `implies: trails = True → trails' = True` to
  `waits` itself, once (SW-4472). It splits an `∨` hypothesis before the goal's
  variable, so `sign: kind = Minus ∨ kind = Bang` costs two cases, not one
  per token kind. Also `wordWithinWithin`, `argLevel`, `atomicArgument`,
  `leftWeaker`, `quietBeforeOf` (two nested `match`es, 8 lines).
- **`cases x then t` when you know what to split.** Plain `cases` chooses
  its own splits and can wander: in `freeReady` it went over the budget.
  Naming the value splits only it (and, where the goal is still stuck on
  one, its fields), so the hand proof's three arms
  become one line (SW-4474):

  ```
  match edge, free with
    | Plain None, _ => byComputing
    | Plain (Some word), any => any first
    | Waiting None | Waiting (Some _), waits => waits
  ```
  ```
  cases edge then free first
  ```

  The arms the closers finish (`byComputing`, a hypothesis) need nothing;
  `t` is the one arm that does work. It may name the split value, which in
  each case stands for that case's constructor (`cases d then ok d k hk`),
  and writes `_` for a field of the split, which has no name
  (`followsCloser kinds _ text ended closes` in `endedReadyCloser`, where
  `ended` is the hypothesis as the case has it).
  It costs about 1.1 to 1.5 times the hand proof. Not when the arms need
  different terms (`mayFollowStops`, `fillSeq`), when the split is of a
  computed value (`piecePasses`' `isCloserText text`), or when `t` is
  costly and tried in many cases: `followsCloser` as `cases closes then
  followsStops … (byComputing, …, byDecision)` checks, at 8 times the hand
  proof's 1.9 ms, since each case decides its `Stops` again where the hand
  proof cites `stopsParen`.
- **An or-pattern when the arms are the same text.** `signSymbolic` was a
  lemma per side (`minusSymbolic`, `bangSymbolic`) and an arm calling each:
  `match sign with | Inl is | Inr is => rewrite is` replaces all three
  (`cases` alone works too, at the cost below). The same goes for a long
  list of constructors with one body: in `lastArgumentPasses`, eleven arms
  `| Paren open (Atom k w) close, joins => (elPasses kinds (Paren open (Atom k w) close) within joins around, byComputing)`
  became one or-pattern arm whose body names the matched `argument`:

  ```
  | Atom _ _ | App _ _ | Infix _ _ _ _ | Prefix _ _ | Paren _ (Atom _ _) _ | … , joins =>
    (elPasses kinds argument within joins around, byComputing)
  ```

  Use `_` for fields the body doesn't need; the formatter ends each line of a
  long or-pattern with `|`. A `match kind with | InfixBinary | InfixArrow =>`
  likewise merges two arms that differed only in the constructor, the body
  writing `Infix kind …`.
- **`_` for what the goal fixes.** In a call, an argument the expected type or
  a later argument determines can be `_`, which shortens multi-line calls:

  ```
  endedWeaker item.trails
    (trailsBack (seen ++ item.words).reverse)
    (seenAppend seen item.words)
    edge
    ended
  ```
  ```
  endedWeaker item.trails _ (seenAppend seen item.words) edge ended
  ```

  `passesAppend` (`joinsAllAppend _ front back edge next (first edge _ holds …)`)
  and `framedExprPasses kinds expr around _ _ within …` are the same. When
  `_` is the wrong guess the error is a type mismatch at the call: write the
  argument back (`framedExprPasses` needs its `doc` spelled in the bracket
  arms, where the argument's own type is a different but equal document).

**Costs, and when not to.** A finisher is slower than a hand term on a tiny
goal: it searches. Measured on SW-4473's branch (the SW-4472 binary, `check
--only <theorem> <Ns> --timings`, two runs each, ms):

| Theorem | Hand term | Finisher |
|---|---|---|
| `parenParsed` | 1.8, 1.8 | `rewrite repeatedly` 3.7, 3.9; with `then cases` 3.4, 3.5 |
| `tupleParsed` | 2.2, 2.2 | `rewrite repeatedly` 4.7, 4.9; with `then cases` 4.5, 4.5 |
| `itemsParsed` | 2.3, 2.3 | `rewrite repeatedly` 3.8, 3.9; with `then cases` 3.5, 3.7 |
| `parenInnerPasses` | 84.3, 92.9 | `cases` 128.4, 120.5 |
| `endsOnStep` | 2.5, 2.0 | `cases` 13.9, 13.2 |
| `allTokensWithout` | 12.3, 10.8 | `cases` at each step 46.8, 38.0 |

`rewrite repeatedly` costs about 2 ms more than the hand tuple, and the `then
cases` after it costs nothing extra now (before SW-4472 it cost 25 to 45 ms:
the older probe notes' figures for these theorems no longer hold). A bare
`cases` on a goal with a real split costs 10 to 40 ms more, and more where
it has to split a large type. So:

- Prefer `rewrite repeatedly` for a conjunction of rewritable parts; add
  `then cases` only when a part is left that isn't a rewrite.
- Keep a hand term where `cases` would split a type of many constructors with
  nothing to guide it (`E-CASES-BUDGET` over 64 cases, as in `followsCloser`,
  `freeReady`, `mayFollowStops`, `fillSeq`), or where the goal is
  a call of a lemma you must name (`cases` doesn't use lemmas: `leftEnded`
  and `closeTrails` end in `E-CASES`, `signFirstAppend` in "found nothing to
  split on").
- Don't put `cases` in a theorem the whole file leans on for its check time
  (the walk's leaves, anything called from a hundred places) unless it
  measures no slower: check the file with `check --no-cache --timings` before
  and after.
- A shorter proof that is slower by a few milliseconds each in a 6-minute
  check is fine; one that turns a 2 ms theorem into 50 ms in a loop is not.

The pilot's result, `tools/fmt/src/Syntax/ParseWalk.sw` and
`Fmt/JoinProofs.sw` (statements unchanged): proof lines 532 to 488 (8.3%) and
1556 to 1438 (7.6%); whole-file lines 1247 to 1201 and 2441 to 2323; check
time within noise of before (about 0.95x and 0.99x, mean of two runs).
Theorems that tried `cases` and kept the hand term, with the reason, are
listed above.

### Finishing from the facts: `byFacts`

`byFacts [lemmas]` (docs/syntax.md, "byFacts") closes a goal that follows from
the facts in scope without a case split: parts of `∧` facts and test facts,
implications and local `∀` facts applied (three deep), a lemma you name whose
premises are facts, an `∃` taken apart, an equation with a variable side.

| The goal | Use | Instead of |
|---|---|---|
| A part of a hypothesis, through `∧`, `(a && b) = True` or a record of proofs | `byFacts` | `Bool.andLeft (Bool.andRight h)`, `h.right.left` |
| An implication or a local `∀` fact applied to what you hold | `byFacts` | `step 3 a b`, `k (g (f x))` |
| A lemma whose premises are parts of facts | `byFacts [lemma]` | `lemma x y h.left h.right.read.left` |
| A conjunction whose parts are such things | `byFacts` | a tuple of `Both`s |
| An `∃` from an `∃` fact | `byFacts` | `match h with \| Witness n p => Witness n p.right` |

**`byFacts` or `cases`.** Use `byFacts` when no split is needed: it never splits
data or an `∨`, so it either finds the proof in well under a millisecond or
fails within 200 attempts. That is a count, not a time: each attempt costs
more with more facts in scope (2.4 ms on
`examples/reject/facts-attempt-limit.sw`, about 5 ms with 120 facts and seven
`g x → g x` loops); `check --timings` lists the attempts each declaration
used. Its error shows the part left open with the nearest facts and the
premise of each that nothing closed. `cases` splits
first and can take seconds to fail. Where a split is needed and every case
then follows from the facts, write `cases then byFacts`. `cases` does
not apply an implication between plain propositions, chain implications, or
apply a local `∀` fact; `byFacts` does all three (SW-4483's probes,
`examples/accept/facts-probes.sw`).

**Lemmas are named, never found.** The brackets take terms (`byFacts [lessTrans,
List.memAppendLeft xs]`), and a term no part used is `L-FACTS-UNUSED`. A
lemma's unknowns are fixed by its conclusion or by a fact one of its premises
is (each fact that fits tried in turn, nearest first); one left unknown fails
it. When a lemma's middle point is in no fact
(transitivity through a value nobody named), give the argument: `lessTrans x y
z`.

**In a case, an `else` or with a rule about a record.** Where a definition
(or a type's declaration) doesn't check and a `byFacts` in it failed, it is
checked once more with a further search, which also uses the equation of the case (`p n = False` under `cases then`), reads `¬(e =
True)` as `e = False`, and lets the premises of a rule settle an unknown its
first premise or its conclusion says too little of (`fine new.book`). So
`byFacts` closes these with no lemma named, and a part `x ∈ a ..< b` from the
bounds (SW-8752), at the price of a second check of
the definition each time. In a slow one, give the fact: `byFacts
[Bool.falseOfNotTrue (p n) h]`, or the rule applied, `rule _ done`.

**Keeping the term.** `check --expand-facts` writes each `byFacts` back as
the term it found, in the form you would write (`imp h.left`, `step 1 (step 0
base)`). Keep `byFacts` where the written term is noise that breaks when a
predicate gains a part (the formatter's `Bool.andLeft (Bool.andRight …)`
chains); expand it where the term is short and says what the proof is.

### One proof for several cases

When arms of a proof read the same, write the text once: an or-pattern, or
a catch-all after the arms that differ (D3694; the sweeps of 19 Nov 2026
joined about 2,650 arms this way, so expect to meet both). The language
guide's "One proof for several cases" (`docs/guide/10-proofs.md`) and
`docs/syntax.md`'s "Or-patterns" are the reference; this is what to watch
for in a proof.

- **An or-pattern arm is checked once per alternative.** The body is
  checked as if written under each alternative, with that alternative's
  names, so every alternative's goal must be provable by the same text. A
  name may have a different type in each: in
  `| Inl same | Inr same => rewrite same`
  (`tools/fmt/src/Fmt/SpellProofs.sw`, `closersApart`), `same` is
  `isCloserText text = True` in one alternative and `text = ","` in the
  other. Every alternative must bind the same names (`E-OR-PATTERN-BINDS`;
  write `_` for a part the body doesn't use). An error says which
  alternative it is in and the types there ("this error is in the
  alternative `Inr same`, where `same: word = "lets"`"), or "in each of the
  2 alternatives" when they all fail alike; a `?` in the arm shows every
  alternative's goal. If one alternative needs a different proof, give it
  an arm of its own.
- **A catch-all after a split is checked once per remaining case.**
  `| Lower | Upper | Num | Float => plain` then `| other => byComputing`
  (`tools/fmt/src/Fmt/Kinds.sw`, `Tok.atomFalseOfWord1`) checks
  `byComputing` for every other constructor of `Tok`, with the goal
  refined for each. Use it when every remaining case closes the same way.
  A catch-all may bind (`| other, same => rewrite same`), at a different
  type in each case. An error names the case ("this arm is checked in 5
  cases, and this error is in the case where `kind` is `Star`").
- **Trap: a catch-all alone isn't a split.** The catch-all is checked per
  case only for the cases the other arms split off. With every other arm
  dropped, `match colour with | other => byComputing` leaves `colour`
  unsplit, and `byComputing` fails with `E-REFL` (`other.code <= 3` and
  `True` aren't equal): it needs the constructor. The SW-4252 sweep hit
  this in four places. Keep an arm that names a constructor, or join the
  arms into an or-pattern (`| Red | Green => …`) before the catch-all; to
  split without naming the rest, `| Red | _ => byComputing` works too.
- **Trap: effect-operation patterns can't be or-pattern alternatives.**
  A `match reify` clause such as `| Parse.stop u, r =>` or
  `| Parse.fatal message, r =>` binds the operation's argument and the
  continuation, and `| Parse.stop u, r | Parse.fatal message, r =>` is
  `E-PARSE` ("expected `=>`, but found `|`"). Keep one clause per
  operation, as in `Parse.runFromSectionLineFromOkTree`
  (`crates/elab/src/std/Parse/ReadsChars.sw`), where the `Parse.stop u, r`
  and `Parse.fatal message, r` clauses both end `(Result.errNotOk h).impossible`.

### Behaviours lanes rediscover

Each of these cost a lane time more than once (SW-4198; all checked on a
scratch file on 19 Nov 2026).

- **A `match` with a proof in an arm takes every variable in scope**
  (SW-7794). A proof written in a computing definition's body, most often
  one `auto` finds (`Http.Wire.no 400 "…"`'s `200 ≤ code ∧ code ≤ 599`,
  an index's bound), becomes a theorem of its own that takes every
  variable in scope, used or not, so that rewriting the proof doesn't
  change the definition's hash (docs/proposals/importer-needs.md §3.2).
  The `match` whose arm holds it has to pass them, so it takes them too.
  Two calls of that `match` that differ only in a variable its arms never
  use then don't compute equal while its test is unknown, and the error
  shows two sides that print the same (`(match xs.get (b - b) with …)` and
  `(match xs.get (b - b) with …)` aren't equal). Split the test first; each
  arm then computes:

  ```
  def code (n: Nat) [auto final: 200 ≤ n]: Nat := n

  def look (searched: Nat) (xs: List Nat): Nat :=
    match xs.get (searched - searched) with
      | None => code 400
      | Some blank => blank

  theorem lookSame (xs: List Nat) (a b: Nat) (h: a - a = b - b): look a xs = look b xs :=
    rewrite h then
      match found: xs.get (b - b) with
        | None => byComputing
        | Some blank => byComputing
  ```

  `rewrite h` alone proves it when the arm is `400` and not `code 400`. It
  is rare: 11 of std's 2,784 lifted matches, 8 of them in `Http/Wire.sw`
  (23 Dec 2026).

- **A lemma's proof is sealed** (D3722). No declaration sees how a theorem
  was proved, only its statement: `byComputing`, `rewrite` and unification
  never compute through a lemma's proof, and `unfolding` can't name a
  theorem (`E-UNFOLDING-THEOREM`). It rarely matters: any two proofs of
  one statement are equal (rule I, docs/core.md "Proof irrelevance"), so
  two terms that differ only in which proof they hold are equal by
  `byComputing`, and a cast into data computes when its ends agree (rule
  K). What stays stuck is a `J` or match into data along a hypothesis
  whose sides differ: rewrite with it instead.

- **An unknown inside a proof isn't inferred.** Since proofs are never
  looked at, an argument that appears only inside a proof can't be worked
  out from it: in `pick ?n p = pick 3 q`, for a `pick` that returns a
  proof, `?n` stays unknown (`E-CANNOT-INFER`). Write the argument out, as
  `Std.Set.Spec`'s lemmas pass their function to `Map.getAlter`
  (D3725).

- **`&&` and `++` group to the right.** `a && b && c` is `a && (b && c)` and
  `xs ++ ys ++ zs` is `xs ++ (ys ++ zs)`: `byComputing` proves both as they
  stand. `Bool.andAssoc` and `List.appendAssoc` have the *left*-nested form
  on their left side, so a bare chain has nothing for `rewrite` to find
  (`E-REWRITE-NOTHING`, "found no `(a && b) && c`"; the note says the goal
  already holds). They fire where the goal spells the brackets, and
  `rewrite <-` goes the other way, as in
  `rewrite <- Bool.andAssoc a b c at h` on `h: (a && (b && c)) = True`.
  Bracket a `Bool` side of an `=` (`((a && b) && c) = …`): `&&` binds looser
  than `=`, so `(a && b) && (c && d) = e` reads as `(a && b) && ((c && d) =
  e)`. How a chain's parts are taken apart is above (`Bool.andRight`).

  ```
  theorem regroup (xs ys zs ws: List Nat):
      (xs ++ ys) ++ (zs ++ ws) = xs ++ (ys ++ (zs ++ ws)) :=
    rewrite List.appendAssoc xs ys (zs ++ ws)
  ```
- **`!=` is a proposition.** In a statement or hypothesis `a != b` is `¬ (a
  = b)`, so `(h: a != b)` is fine (and the same as `a ≠ b`), but `(a != b) =
  True` is `E-NOT-A-TYPE` ("in a statement, `!=` is the proposition, not a
  `Bool`"; the note says to ascribe `((a != b): Bool)` for the test). To say
  a *test* is false, write `(a == b) = False`, and turn it into `a ≠ b` with
  `DecEq.soundFalse a b h` (`import Std (DecEq)`; §3, "A decision is a
  record"). `a ≠ b` doesn't give `(a == b) = False` by `byComputing`: the
  equality test is stuck on `a` and `b`.
- **`if x == y` and `if x = y` are different terms** (SW-5881; probed in
  `docs/proposals/non-linear-patterns.md`). `x == y` is a `Bool` test,
  `(x.decEq y).holds`; `x = y` is the proposition's decision. `auto` and a
  `decreasing` call read the fact of either (`if n == 0 then … else f (n -
  1)` checks as `if n = 0` does). What differs is what a proof then holds:
  `if h: x = y` names `h: x = y` in the `then` branch and `¬(x = y)` in the
  `else`, so `rewrite h` works at once, while a `==` test gives the proof
  `(x == y) = True` or `= False` (as a guard's fact, above), to turn into `x
  = y` or `x ≠ y` with `DecEq.sound` or `DecEq.soundFalse`. So where a
  definition's proofs will rewrite with the equation, write `=`; `==` stays
  right for a plain test and for `Bool`-valued code (`&&`, `filter`
  predicates). Changing one to the other changes the definition's hash and
  the shape its proofs see, which is why there is no lint: whether a proof
  will want the equation is the author's call.
- **Importing.** Import a name from its namespace: `import Std.List (map)`
  (`import Std.List (map as listMap)` renames).
  There is no way to write the method's qualified name as the item:
  `import Std (List.map)` is `E-PARSE` ("expected a name to import") and so
  is `import List.map` ("expected a namespace"). Where you only need a call,
  `xs.map f` needs no import, and `List.map xs f` needs `import Std (List)`. Two `(..)` imports that both bring a name make each *use* of it
  `E-AMBIGUOUS` (`import Std.List (..)` and `import Std.Option (..)`, then
  `map`: "`map` could mean `List.map` or `Option.map`"); the note's fix is
  to import the one you want by name, which wins over any `(..)`. Parameter
  order is the data first: `map xs f`.
- **`rewrite` takes an equation, not a definition's name.** `rewrite double
  then …` with `def double (n: Nat): Nat` is `E-REWRITE-RULE` ("this has
  type `Nat → Nat`, which isn't an equation"). To unfold: `byComputing`
  when the call's arguments let it compute (a plain `double n` does, `n + n`
  being its body); `f.unfold x` for a `decreasing` definition (`rewrite
  half.unfold n then …`; the goal then shows the step as `(step of half) …`); an
  arm's equation `f.eq2` where the call is stuck on a variable (§3, "Arms
  have equations").
- **A `match` refines the hypotheses too.** After `match c: isBig n with`,
  a hypothesis `found: pick n = Some m` has `isBig n` replaced in each arm,
  so `rewrite c at found` there is `E-REWRITE-NOTHING` and the error says
  the `match` replaced it. Use `found` as it is. (The example's `True` arm
  gets `W-UNREACHABLE`, since `found` is already `None = Some m` there; that
  is a warning, not a failure.) §4, `E-REWRITE-NOTHING`, has the example file.
  The same goes for a generated equation (`rewrite classify.eq.none xs r at
  found`) whose left side computes to a term with the scrutinee in it: the
  error says `found` was already refined by the `match`
  (`examples/reject/rewrite-equation-refined-by-match.sw`, SW-6257).

  ```
  theorem asIs (n: Nat) (m: Nat) (found: pick n = Some m): n = m :=
    match c: isBig n with
      | True => Void.impossible (Option.noneNotSome m found)
      | False => Option.someInjective found   -- not `(rewrite c at found)`
  ```
- **A fact in a record's field is refined only once the field has a
  name.** A hypothesis `held: Holds x` shows the record's parameters, not
  what its field `none: half x = None` states, so `match h: half x with`
  finds nothing (`W-MATCH-NOT-FOUND`, whose note names the field). Bind it
  first: `let none := held.none`, then the `match`
  (`examples/accept/match-found-record-field-let.sw`).
- **A guard in a proof's `match` refines the goal, as `match` on its
  condition does** (D3701). In a theorem, `| c if c == '(' => …` replaces
  `c == '('` by `True` in the arm and by `False` in the arms below, in the
  goal and in the hypotheses, so a goal stuck on the program's `if c ==
  '(' …` computes and a proof can follow a guarded program arm for arm.
  A hypothesis whose type mentions the condition is refined too, under
  the name the arm gives it; where that fails and the condition is a
  `Bool` variable (`| 0 if flag => …`), it is split where it is, as
  `match flag` would, so `flag` itself is `True` in the arm and `False`
  below.
  The arm gets the fact `(c == '(') = True` and the arms below `(c == '(')
  = False` (a decided proposition `P` gives `P` and `¬P`); `cases` and
  `arithmetic` use them, and the goal lists an unnamed guard's fact as a
  line under the context, in the arm's names (`c == '('`, a `Bool` fact that is `True` printed bare, then `(c == '(') = False` below; a named
  guard, `| c if g: c == '(' => …`, shows as `g`, in the arms below as the
  fact), as it lists a catch-all's (`examples/goals/guard-facts.sw`). A `rewrite g` or `rewrite f.eqK … g` there
  finds nothing to rewrite: drop it (`L-REWRITE-UNNEEDED`, for a
  rewrite of the goal or `rewrite … at h`; the proof must check without
  it, else the error stands and the guard splits as before). Where the goal
  can't be generalised, or an arm fails refined but checks unrefined, the
  guard gives the fact without refining;
  `match g: c == '(' with | True => … | False => …` then tells you why
  (`E-MATCH-MOTIVE`).
- **A `?` prints its goal only when the checker reaches it, and only `?`
  does.** There are no named holes in a proof: `?hole` is `?` applied to a
  name `hole` (`E-UNKNOWN-NAME` for it, and a goal `(x: _) → _`). A bare `?`
  prints `[GOAL]` with the names in scope and the goal, in a theorem's
  body, a `match` arm (even with an error in a sibling arm), a `rewrite … then
  ?`, an argument (`Nat.leTrans a b c h1 ?`) or after `cases then`. It
  prints no goal when an error comes earlier on the path to it (`let x :=
  oops` then `?`, or `rewrite zzz then ?` with an unknown rule), when its
  declaration doesn't parse (a bad `calc` line), or when it has no
  type to be checked against (`let x := ?` says "the type here isn't known
  yet"). To see a goal reliably, use `stitchwort goal --at FILE:LINE[:COL]`
  (docs/syntax.md, "The goal at a point"): it needs no `?` and still answers
  past an earlier error, and on a `rewrite` rule or a `calc` line it gives
  the goal before and after (`before ⊢ …`, `after ⊢ …`). Without a project,
  pass the file: `stitchwort goal --at scratch.sw:4:19`.
- **A proof block goes by indentation, not braces.** A sequence of `let`s
  and a closing term is written on indented lines, with no `{ … }`. A
  brace after `:=` is a record literal or update: `:= {` then `byComputing`
  is `E-NOT-A-RECORD` ("this record literal needs a record", the goal type
  `a = a` isn't one), and with a `let` inside it is `E-PARSE` ("expected
  `|` and the fields to update, but found `}`"), which points at the closing
  brace, far from the cause. Delete the braces and indent the lines.

  ```
  theorem block (a b: Nat): a + b = a + b :=
    let same := a + b
    byComputing
  ```

### Cost bounds through a `{Fail}` computation

You want `f.time input ≤ …` where `f` can fail. Its time function is the
cost of the steps before the failure, so it has the shape `1 + (p +
Effect.foldComp done (o rest => 0) (parseIds input))`: `p` is the cost of
producing the computation, and the fold adds what the program does only if
it finishes (`done`) and nothing if it stops at the failure. The std lemmas
(`Effect.foldCompStopAtMostBy`, `List.mapFailTimeLe`; the `{Fail}` section of
[syntax.md](syntax.md#lemmas-about-fail-computations)) bound that fold. The
trouble is joining them to your function.

**Why you can't write the plumbing.** The lemmas are about `Effect.Comp op
res a`, with `op` and `res` generic. To state the middle equation yourself
you would write the row `Effect.Effects.Ops op res`, which is internal to
std (`E-STD-INTERNAL` where a program names it). And `f.failTime` takes
hidden implicit arguments (the row, the divergence, the result type): where
the elaborator can't infer them it silently picks the empty row, so the
statement you wrote means something else and the error shows up where you
use it. So don't restate anything: let the *equation about the real time
function* supply those pieces.

**The pattern: state a helper with holes, fill the holes in order.** Prove
the bound once as a local `let` whose parameters (`done`, `t`, `p`, …) are
the unknowns, with the cost equation as the first hypothesis. Then apply it
with `_` for each unknown and `byComputing` for the equation. This is
`solveAtMost` in `aoc/src/Aoc/Year2026/Day01/Proofs/Cost.sw`, shortened
(an excerpt, not checked as written here; the file checks):

```
let finish: ∀ (done: List ContainerId → Nat) (t p x l: Nat) =>
    t = 1 + (p + Effect.foldComp done (o rest => 0) (parseIds input))
    → p ≤ 73 * m + 66
    → (∀ (ids: List ContainerId) => done ids ≤ bound (ids.length + 0))
    → … → t ≤ x * 2131 + 1521 :=
  done t p x l eq parsed most … => …
finish _                      -- done: unknown, learnt from the equation
  (solve.time input)          -- t
  (parseIds.time input)       -- p
  (m * (m.log2 + 1)) …        -- x, l: the bound you chose
  byComputing                 -- the equation: this is what fixes `done`
  (parseIdsAtMost input)      -- p's bound, an earlier theorem
  (ids => …)                  -- each result's cost: now `done ids` is known
```

In order, and why:

1. **Name what you know and what you choose.** `t` and `p` are given
   outright (`solve.time input`, `parseIds.time input`), and so are the
   bound's pieces `x` and `l`, because you choose them. Only `done`, the
   per-result cost inside the fold, is written `_`.
2. **Put the equation first, and prove it with `byComputing`.** It is the
   only argument that mentions `done`, and both sides are computed from the
   real definitions, so comparing them tells the checker what `done` is. You never write the
   effect row or the implicit arguments; they come from `parseIds`'s own
   type.
3. **Then the bounds on the known pieces** (`parseIdsAtMost input`): their
   types don't depend on the unknowns.
4. **Last, the arguments about `done`**, as lambdas (`ids => …`). Their
   goals mention `done`, so they can only be checked once step 2 has set it.
   Inside the helper, `Effect.foldCompStopAtMostBy` turns that per-result
   bound into a bound on the fold, and a final `arithmetic` adds it up.

`parseIdsAtMost` uses the same shape with `total _ byComputing (mapped _ _
(List.mapFailTimeLe lines _ _) (line => …))`: `total`'s `_` is the cost of
the mapped lines, found by the equation, and `List.mapFailTimeLe`'s `_`s
(the per-line cost function) are found from it.

**The failure: "the goal still has unknowns".** If an argument that needs a
hole's value comes before the argument that fixes it, you get:

```
[E-ARITHMETIC] Error: `arithmetic` needs to know the goal
  │       arithmetic [part1AtMost ids, second])
  │ the goal still has unknowns the compiler hasn't worked out
  │ Note: give the missing arguments, or a type annotation, so the goal is
  │       known before `arithmetic`
```

(the code is `E-ARITHMETIC`, from `crates/elab/src/omega/`.) Moving the
equation hypothesis last in `finish`, and `byComputing` last in the call,
produces it (checked on `solveAtMost`, 2 Dec 2026): the `ids => …` lambda is then checked while `done` is
still `_`, and its `arithmetic` has no goal to read. The error points at the
`arithmetic`, not at the hole. To fix it, make the unknown's source come
earlier: put the equation hypothesis first in the helper's type (and
`byComputing` first among the arguments). If a lambda's goal is still not
known where it is written, give it a name with its type on a `let` first,
as `grows` does in `solveAtMost`.

### Proving two effectful computations equal

**When you need it.** You wrote a faster parser (`Parse.pickBy`, which
searches the values' words without building `(word, value)` pairs on every
call) and want it to be the old one (`Parse.pick`) so that every lemma proved
about the old one carries over. State `pickBy … = pick …` once
(`Parse.pickByIsPick`, `Parse/ReadsChars.sw`), then `rewrite` with it in
`readsPickBy`, `runsPickBy` and the rest (`Parse/RunsChars.sw`). An equation
between computations is a statement about `Effect.Comp` values, so it is
proved by comparing them operation by operation.

**The recipe.**

1. **See why `byComputing` alone fails.** Both sides are a call to an
   operation (`Parse.literal`) with a continuation, but the continuations
   differ: one searches the values, the other their pairs, so the sides
   first differ at `values.head` against `(word values.head, values.head)`.
   `byComputing` on the statement is `E-REFL` ("`byComputing` can't prove
   this"), and its Note 2 shows where they differ.
2. **Peel the call.** `Eq.cong (Effect.Comp.Call _)` makes the goal that the
   two continuations are equal, and `Quot.funext _ _ _ _` turns that into a
   goal for each answer the operation can give (`match | True => … | False
   => …`). A branch where both sides compute to the same thing is
   `byComputing`.
3. **Prove the loop as its own lemma.** The search recurses over the list, so
   state the part after the first operation as a theorem about a general
   `next` (`Parse.thenPairsIsWords`, by induction on the list: the same
   `Eq.cong`/`Quot.funext` step, then the lemma itself on the tail).
4. **Name each continuation.** What follows the search (`found => match found
   with …`) must be a `def` of its own, one per side (`Parse.pickFound`,
   `Parse.pickByFound`), so the proof can write it as the function
   argument of `Quot.funext`. A `…Paired` wrapper (`Parse.pickFoundPaired`)
   is the one side expressed in the other's terms.
5. **Finish with the bind.** `Eq.cong [x := …] [y := …] (Effect.bind _)` then
   `Quot.funext _ _ x y (match | None => … | Some found => byComputing)`
   compares the two continuations case by case.

The worked proof, as in std (`Parse.pickByIsPick`):

```
theorem Parse.pickByIsPick ∀ (values: NonEmptyList a) (word: a → Text):
    Parse.pickBy values word = Parse.pick (values.map (value => (word value, value))) :=
  Eq.cong
    (Effect.Comp.Call _)
    (Quot.funext _ _ _ _ (match
      | True => byComputing
      | False =>
        (Eq.trans
          (Parse.thenPairsIsWords values.tail word (Parse.pickFound values word))
          (Eq.cong
            [x := Parse.pickFoundPaired values word]
            [y := Parse.pickByFound values word]
            (Effect.bind _)
            (Quot.funext _ _ (Parse.pickFoundPaired values word) (Parse.pickByFound values word) (match
              | None => rewrite List.mapMap values.tail Pair.fst (value => (word value, value))
              | Some found => byComputing)))).flipped))
```

**Pitfalls.** Each was reproduced on a scratch file with the release
binary (20 Dec 2026, SW-7411), by breaking the proof above.

- **Writing a continuation inline.** `[x := (found => match found with |
  Some v => v | None => Empty.absurd Parse.stop())]`, or
  `Quot.funext _ _ (found => Parse.pickFoundPaired values word found) …`,
  is `E-ABILITY`: "this may perform `Parse`, which isn't allowed here", at
  the `Parse.…` call inside the lambda. A continuation is effectful, so it
  can't be written in a theorem; name it as a `def` (step 4) and apply the
  `def`.
- **Leaving the function arguments of `Quot.funext` as `_`.** The `None`
  arm then fails with `E-REFL` (`byComputing` can't prove this) between the
  real goal and `_y None`: the unknown function was never solved. Pass the
  two named `def`s. (Here `[x := …]`/`[y := …]` on `Effect.bind` could be left
  out and the proof still checked, so write them only if the checker asks.)
- **`byComputing` or `rewrite` in an arm that needs the other side's
  shape.** These fail loudly, not silently: `byComputing` in the `None` arm
  is `E-REFL` showing the two `Literals` lists after computing
  (`[…, ..(values.tail.map …).map Pair.fst]` against `[…, ..values.tail.map word]`),
  and `rewrite List.mapMap …` in the `Some` arm, where the goal already
  holds, is `E-REWRITE-NOTHING` ("found no … in the goal", with the note
  that `byComputing` proves it). Read the printed goal, then use the one that
  fits the arm. When the sides contain a `match` written inside a std
  function (`Parse.pick`), the error adds a note that the compiler turned it
  into a function source can't name, and what to do: give it a `def`.
- **Anything effectful in a theorem body**, e.g. a bare `Parse.mark()` as the
  proof: `E-ABILITY`, as above, with the note to add `Parse` to a function's
  type. A theorem has no ability row; talk about the computation through a
  `def` that runs it (`Parse.thenPairs`, `Parse.pickFound`).

## 4. Common errors and what they usually mean

Each was run on the example named; the output is quoted, shortened.

- **`E-CANNOT-INFER`**: a type isn't known yet where it's needed, usually a
  lambda's parameter or a record literal before what fixes it
  (15 items in agentic-proving.md §5 D). Annotate it.

  ```
  [E-CANNOT-INFER] Error: can't tell what `p` is, so can't look up `.name`
    Note: … annotate it, as in `(p: Person) => p.name`, or write the function's full name
  ```
  (`examples/reject/dot-cannot-infer.sw`.) `E-UNSOLVED` ("can't work out an
  implicit argument") is the same problem for an implicit: give it with
  `f [x := …]`. An implicit that a definition applied to it fixes, as
  `doc` in a lemma's `(head: Is doc shape)`, is worked out from an argument
  of type `Is (Nest 2 x) shape`, even though `Is` computes on `doc`, so
  lemmas can take such binders implicitly
  (`examples/accept/unknown-solved-from-whole-arguments.sw`). Only an
  unknown that is a whole argument of the call is solved so: one inside an
  argument (`Is (Nest ?n x) shape`) still needs the computation, or
  `[x := …]`, to fix it. An unknown predicate facing one given as
  `(place hang => …)` is solved with it only when a data unknown of the
  same call (a `doc`, not a function or a type) faces a known argument
  too, as in `HangLays kinds doc indent pre post`
  (`examples/accept/unknown-solved-beside-lambda-argument.sw`). A thunk
  given as `() => …` needs no such neighbour: `Parse.Follows same alike
  (() => bump()) (() => bump())` fixes `p` and `q` of a lemma taking them
  implicitly (`examples/accept/unknown-solved-facing-thunk.sw`). Its
  continuations `j` and `k` are fixed too once `p` and `q` are: what the
  first parser read, stuck inside the goal on a variable the goal binds,
  is abstracted from the rest of the goal's parser
  (`examples/accept/continuation-solved-by-abstracting.sw`). Where two
  docs compute alike (`[Doc.text t, ..rest]` and `rest` under
  `allKeysFrom`), a hypothesis read first can fix the wrong one: give it
  with `[docs := …]`.
- **`E-REFL`**: the two sides don't compute to the same value. Usually the
  goal is stuck on a variable (needs a `match`, `cases`, or a lemma such as
  `Nat.addComm`), or the statement is false; check the counterexample note.

  ```
  [E-REFL] Error: `byComputing` can't prove this
    │ theorem plusComm (n: Nat) (m: Nat): n + m = m + n := byComputing
    │                                                       ╰─── `n + m` and `m + n` aren't equal
    │ Note: `byComputing` proves `a = b` only when both sides compute to the same value
  ```
  (`examples/reject/plus-comm-by-rfl.sw`.)
- **`E-CASES`**: a case nothing closed. The notes give that case's
  hypotheses, its goal, and often a counterexample, which usually means the
  statement is false:

  ```
  [E-CASES] Error: `cases` couldn't close the case it reached by the splits a = True, (n <= 2) = False
    Note 1: h: n ≤ 3
    Note 2: goal: False = True
    Note 5: this statement is false; a counterexample: a = True, n = 3
  ```
  (`examples/reject/cases-open-case.sw`.) If it's true, give the case's
  proof with `cases then t`. The splits are in the order they were made, the
  nearest to the open case last. A value it split on is shown as the call it
  came from, as the statement or a definition it uses writes it, where one is
  found that is shorter (`(holdById id).first.means way theatre = None`, not
  the filter that computes to). A name with a `✝` can't be written in the
  proof (`now✝` is an earlier `now` than the one in scope), and `_` stands for
  a value nothing else in the message mentions.
- **`E-CASES-BUDGET`**: more than 64 cases, or more than 20 million
  evaluation steps (a goal holding a large computation, such as a whole
  drawn map; state the fact about one row or cell instead and prove that).
  The note says what it split,
  and, when every variable is finite, points at `Finite.check`
  (`examples/reject/cases-budget.sw`). Otherwise prove a fact that decides
  several cases at once and pass it with `cases then t`, or `match` by hand.
  If `t` has a `cases` of its own (`cases then Sql.Steps.transaction cases`),
  try `t` without the `cases then`.
  A record type with many fields can exhaust the budget without an
  interesting case: `cases` falls back to splitting each field, and 11
  fields of a few values each multiply past 64 cases. Match on the
  constructor first (`match r with | Row a b … => cases`), then use `cases`
  on the one field that matters.
  The same error comes sooner when a case grows too large to split: a
  goal and hypotheses that, written out in full, have more than a million
  parts, where what is split is in the large part itself
  (`examples/reject/cases-split-too-large.sw`). A large part that it isn't in,
  such as the hash of a token, doesn't matter.
- **`E-ARITHMETIC`**: the facts don't give the goal. "an integer model …
  satisfies the facts" names values for the atoms; often a fact is missing
  (pass it in `arithmetic […]`) or an atom hides arithmetic (`x % 2`, `x / 2`,
  a call). With a counterexample note, the statement is false
  (`examples/reject/omega-integer-model.sw`). Very large coefficients fail
  differently: near 2^160 they are "too large" for the search, and a chain
  near 2^106 runs it out of budget, so keep coefficients under about 2^110.
  State small lemmas that eliminate one variable per call instead of one
  `arithmetic` over the whole chain.
- **`E-MATCH-MOTIVE`**: generalising a `match`'s scrutinee makes the type
  ill-formed, because something else in the type depends on it. The note
  says the fix: a top-level helper with a written signature
  (`examples/reject/match-bad-motive.sw`).
- **`E-REWRITE-*`**:
  - `E-REWRITE-NOTHING`: the left side isn't in the goal as written, nor as it computes. The
    notes show the goal "as written" and "as it computes", and say when the
    goal already holds by computing (`examples/reject/rewrite-nothing.sw`).
    When the note says the goal already computed past the rule, a side with
    no variables has folded to a literal: close that step with `byComputing`,
    or use `J` with an explicit motive. The elaborator also folds closed
    constants in a type annotation (`Float.Model.pow2 1074` becomes its
    value), so a rule about `pow2 1074` can silently find nothing there;
    `J` with the motive written out works.
    A `match c: e` refines the hypotheses that mention `e` as well as the
    goal, so inside its arm a hypothesis already has the branch's form: use
    it as it is rather than rewriting it
    (`examples/reject/rewrite-refined-by-match.sw`). A proof follows a
    program's `if` by matching on its `Bool` (its condition), or on the
    comparison's decision when the arms need its proofs; also for `if a && b`: one
    `match e: a && b with` refines the goal, and `arithmetic` reads `e` as
    `a ∧ b` or `¬(a ∧ b)` (`examples/accept/match-if-and.sw`). Usually the goal
    unfolded the definition first: rewrite with a lemma about the unfolded
    form, or state the step with `calc`.
  - `E-REWRITE-NO-RULES`: a definition listed by name gives no rules because
    every arm is an unguarded constructor pattern, so its calls already
    compute (a guarded arm is a rule, its guard a premise found as for
    `rewrite f.eqK`: `examples/accept/rewrite-repeatedly-guarded.sw`). Close
    with `byComputing`, or list one of its arm equations instead
    (`rewrite f.eq1`). When other listed names do give rules, it is
    `W-REWRITE-NO-RULES` at that name and the call continues without it
    (`examples/reject/rewrite-repeatedly-no-rules.sw`,
    `examples/accept/rewrite-repeatedly-no-rules-warning.sw`).
  - `W-MATCH-NOT-FOUND`: a `match h: e` whose `e` is in neither the goal nor
    a hypothesis (as they compute) refines nothing, so each arm has the goal
    unchanged. It is given when the arms don't use `h`, and also when they
    fail to check, so that the arms' errors (an unsolved `?42`, an unfolded
    parser run) are read beside the cause. The note shows the goal as the
    search saw it; write `e` as that shows it. (A function argument written
    `f x` where the goal has `y => f x y` is found as written, unless the
    occurrence is only inside a call.) Day 12's `% 90` against the program's
    `% 45` is this (`examples/reject/match-not-found-arm-fails.sw`).
    An unnamed `match` is given it too, but only when its arms fail: it
    is often a case split for the arms' own sake (SW-1721,
    `examples/reject/match-not-found-unnamed.sw`).
    **Decisions that depend on each other are nested, not matched
    together.** `match e1, e2 with` looks for both expressions before
    deciding either. A program that tests `e2` only after `e1` came out one
    way (`let Some x := e1 else …` and then `let Some y := e2 else …`, or a
    `match` inside an arm) has `e2` inside an arm of its first decision,
    which the search never reads: a hypothesis about the program shows `e2`
    only once `e1` is decided. So the one `match` refines for `e1` alone,
    the impossible cases aren't dropped (`E-NONEXHAUSTIVE` for `Some _,
    None`), and the warning names `e2` and says to nest: `match e1 with |
    Some x => match e2 with | Some y => …`, one `match` for each decision,
    in the program's order; or `cases`, which takes the decisions in that
    order itself. The `E-NONEXHAUSTIVE` beside the warning marks the
    expression not found and says the case it lists may be impossible; it
    offers no arm to add (SW-7839). (SW-7751,
    `examples/reject/match-two-decisions-at-once.sw`; `quoteNeverOver` in
    `docs/guide/examples/quotes.sw`). Expressions the hypotheses show side
    by side (`f a = Some 1 ∧ g b = Some 2`) can share a `match`.
  - `E-REWRITE-MOTIVE`: replacing the term makes the goal ill-typed, usually
    because an `auto` proof (the `i < xs.length` in `xs.getLt i`) is about
    it. Rewrite a larger term (`xs.getLt i`), or use `calc`
    (`examples/reject/rewrite-motive-auto.sw`).
  - `E-REWRITE-PREMISE`: the rule matched but its premise (`x ≤ n`) isn't a
    hypothesis and `arithmetic` can't prove it; give it in the rule
    (`examples/reject/rewrite-premise-unproved.sw`).
  - `E-REWRITE-NO-GOAL`: no expected type; ascribe it, `(rewrite p then t: a = b)`,
    or use `rewrite p at h`. A `rewrite p` on a line of its own above a block's
    result is a statement with no goal; write `rewrite p then result`
    (`examples/reject/rewrite-no-goal-statement.sw`).
  - `E-REWRITE-BUDGET`: the comparisons were too expensive. That says
    nothing about whether the occurrence is there; use a more specific rule
    or `calc`.
  - `W-REWRITE-UNCONFIRMED`, `W-MATCH-UNCONFIRMED`: the search over what
    the goal computes to ran out (the goal is too large unfolded, or the
    budget went), where the `rewrite` or `match` used to fail with
    `E-RESOURCE` or `E-REWRITE-BUDGET`, so the term was replaced only where
    the goal and hypotheses show it, without checking for copies inside
    calls. The proof is still checked in full: a copy left inside a call
    makes a later step fail (the body, an arm) with its own error, never
    makes a wrong proof check (`examples/accept/as-written-unconfirmed.sw`,
    `examples/reject/as-written-unconfirmed-copy.sw`). Neither is given
    where copies can be ruled out, as beside a large `digest token` for a
    `match` that isn't only about `token`
    (`examples/accept/match-beside-too-large.sw`). To get the full
    search back, make the large argument a variable. A near miss the goal
    repeats (the same call, computed, wherever a definition's body is
    copied) is compared once, so it doesn't use up the budget
    (`examples/goals/rewrite-repeated-near-miss.sw`); and where the goal is
    too large, a near miss shown beside the occurrence (`at 3001 * at 2999`
    for `at 3000 * at 3000`) gets a bounded share of the budget, past which
    it is left like a copy inside a call
    (`examples/accept/rewrite-near-miss-bounded.sw`).
- **`E-AUTO-NONE`, `E-AUTO-FALSE`, `E-AUTO-STUCK`**: no decision procedure
  (or one not yet checked, `examples/reject/auto-waiting.sw`); the
  proposition is false (`examples/reject/auto-membership-absent.sw`); it's
  stuck on a value not known here:

  ```
  [E-AUTO-STUCK] Error: can't decide `(b || not b) = True` here
    ╰── it involves values that aren't known here, and computing it doesn't settle it
    Note: establish it first, with `if h: … then … else …` or `match h: … with`
  ```
- **`E-TERMINATION`**: a recursive call isn't on a piece of an argument.
  Add `decreasing e`, or recurse on the pattern's own variable:

  ```
  [E-TERMINATION] Error: can't show that `half` terminates
    ╰── this recursive call might not terminate: the 1st argument, `predecessor n`, isn't seen as smaller
  ```
  (`examples/reject/non-structural.sw`.) When the recursion follows a value
  that isn't a part of an argument (halving a number, walking a graph),
  choose in this order ([fuel.md](proposals/fuel.md) §4, the guide's
  "Fuel, and when to use it"):
  1. `decreasing` when the measure is in the code's own values (no fuel,
     no out-of-fuel arm, an `unfold` equation for proofs);
  2. fuel computed from a real bound of the input (the number of states,
     cells or characters left), with a theorem that it is enough, or that
     running out means something ("it loops");
  3. fuel with an explicit give-up (`Option`, `Fail`, an `OutOfFuel`
     outcome), only after trying to prove termination; theorems that
     depend on the cap say so; never a value of the answer's own type;
  4. `{Partial}`, only for a process meant to go on indefinitely or whose
     termination can't be proved;
  5. never an arbitrary constant with a silent fallback.

  **`E-DECREASING`** is the same with
  `decreasing`: the message shows the goal (`n - step < n`) and what's in
  scope; give `[decreasing := …]` or guard with `if … then`
  (`examples/reject/decreasing-missing-proof.sw`). A later call's decrease
  can't come from an earlier recursive call's result: the checker knows the
  arguments' parts, not facts about the function's own result. Take the
  result apart and guard the next call (`| Succ k => if h: k < n then f k
  else …`), or carry the bound in an argument (SW-976 item 6, AoC 2021 day
  16's decoder; it used the run-time guard).

  ```stitchwort
  def throughResult (n: Nat): Nat
      decreasing n
  :=
    if one: 1 < n then
      match throughResult (n - 1) with
        | Zero => 0
        | Succ k => if h: k < n then throughResult k else 0
    else 0
  ```
- **`E-RESOURCE`** ("ran out of resources"): not a type error and not a
  failed test; the checker gave up within its limits. In proofs it usually
  means a definition is being computed in full, on a big literal or on
  unknown arguments. Run on a scratch file
  (`theorem evenBig: isEven 3000000 = True := byComputing`, with `isEven (Succ
  n) = flip (isEven n)`, so each call waits for the one inside it):

  ```
  [E-RESOURCE] Error: ran out of resources: it recursed more deeply than allowed
    │ theorem evenBig: isEven 3000000 = True := byComputing
    │                    ╰──────────────────── while checking this
    │ Note 1: this isn't a type error or a failed test: there's no answer within the limits
    │ Note 2: it happened while checking `evenBig`
    │ Note 3: it ran out while unfolding `flip`
  ```
  The last note names the definition being unfolded (for "a value was too
  large to write out" too, unless it is the standard library's); when it
  doesn't, find it by replacing parts with `?`. Then see §6. Other forms:
  "a value was too large to show" (aoc/NOTES-2024.md:1479–1485). A `match`
  that runs out on a call given a number also says so: "`outer` is called
  here with the number `12`, so it is computed in full: make the number a
  variable, stating a lemma for any `n`, and use the lemma with `12`"
  (a capped check now falls back to `W-MATCH-UNCONFIRMED` instead:
  `examples/accept/as-written-unconfirmed-slow-check.sw`).

  `E-RESOURCE` points at the declaration, not the pass that gave up. To see
  where it happened, run the check with `STITCHWORT_TRACE_RESOURCE=1` on a
  release build made with line tables
  (`CARGO_PROFILE_RELEASE_DEBUG=line-tables-only`): it prints the kind of
  limit and a backtrace on stderr with file and line numbers
  (`RUST_BACKTRACE` isn't needed; docs/testing.md).

  A declaration is often checked in several ways. Where one found an error
  and another ran out, the error is reported, with a note that another way ran
  out: look at the error first, but the proof may be right and only too
  expensive to check.

  A check can take minutes before it runs out (its limit is 10 billion
  evaluation steps, and some of the ways of checking a declaration that are
  tried after one failed have a limit of their own). While it runs, `stitchwort check` says which
  declaration it is on and what it is unfolding, after 250 million steps
  (about 7 s) and each time the steps double. If it is trying a declaration
  again after an error, it says where that error is a few seconds after
  meeting it, and prints the error itself once every way has failed. A note on
  the steps:

  ```
  note: still checking `Main.t`: over 250,000,000 evaluation steps so far, unfolding `countdown` (each way of checking it stops at 10,000,000,000, so the total may be more)
  ``` Two of the roguelike's
  three failures in one proof were this (games/rogue/PROOFS.md:216–226).
  A `rewrite` or `match` whose goal (or a hypothesis) is too large once its
  calls are computed, on a call with a large literal such as
  `settle plan 1000`, no longer fails this way when the term is shown in the
  goal: it is rewritten or refined where it is shown, with
  `W-REWRITE-UNCONFIRMED` or `W-MATCH-UNCONFIRMED` (below). Where it
  isn't shown, it is still `E-RESOURCE`: state the lemma for any `limit`
  and instantiate it (AoC 2020 day 11's `settledExactly`).
  A hypothesis that is only carried along no longer runs out either: a
  `rewrite` at another hypothesis, a tuple `let` on a lemma's proof, or a
  `match` on an expression reads every hypothesis back, and one whose calls
  compute to something too large to write out (`big: q (grow 30 (Leaf x))`)
  is read with its calls as written instead, and an open goal shows it that
  way (`examples/accept/large-hypothesis-carried.sw`, SW-4091). A
  `match` that can't see an occurrence of what it matches on inside such a
  call leaves that hypothesis unrefined, and one that refines such a
  hypothesis where it shows the term warns `W-MATCH-UNCONFIRMED`
  (`examples/accept/large-hypothesis-match.sw`). What still runs out is a step whose
  own target is that large, such as `rewrite same at big` itself: the error
  points at the step. Then prove the step once with the large part as a
  function's argument and apply it, so that the value is never written
  out: with `transport (p: Nat → Prop) (x z: Nat) (e: x = z) (h: p x): p z
  := rewrite e at h then h`, the step is
  `transport (n => q (grow 30 (Leaf n))) x z same big`.
- **`E-TYPE-MISMATCH` with a computed type**: the expected type is shown as
  it computes, which can look unlike what you wrote: `lcg seed < 2147483648`
  is expected as `… % 2147483648 ≤ 2147483647`, and `Nat.modLt _ _` with
  holes then doesn't match. Give the lemma its arguments
  (`Nat.modLt (seed * 1103515245 + 12345) 2147483648` checks).
- **`expected Float.isValid N`**: a local equation about a float constant
  in scope (`pv: Float.Model.pow2 1074 = …`, or one about `units` of a
  literal) can make the checker fill a
  float literal's validity proof with `pv`, giving `expected Float.isValid N`.
  Inline the step with `byComputing` instead of keeping the local equation
  (bug SW-3887).

When a message hid the real problem (22 items in agentic-proving.md §5 C), say so in the
report: messages get fixed from those reports.

## 5. Finding lemmas

Std has about 2,500 theorems (`grep -rhoE "^theorem [A-Za-z.]+"
crates/elab/src/std | wc -l` counts 2496). Our lanes twice rewrote lemmas
std already had, and found others only by grepping (aoc/NOTES-2024.md:373,
7934–7937). Search by type before writing a lemma: `stitchwort search`
finds std's and the project's theorems (and functions) by the shape of their
statement, and says what to import
([syntax.md](syntax.md#lemma-search-stitchwort-search)):

```
stitchwort search 'List.length ((_: List _) ++ _) = _'   # a statement's shape
stitchwort search '⊢ Not (Less = Greater)'              # conclusions only
stitchwort search '(?a: Nat) ≤ ?b → ?b ≤ ?c → ?a ≤ ?c'  # ?x: the same term each time
stitchwort search --rewrite 'List.map (List.map _ _) _' # equations and Iffs to rewrite with
stitchwort search 'Nat → List _ → List _' --definitions # a function by its type
```

Write the statement as you would state it; search meets std's other ways of
writing the same thing (SW-2186). `m == n` on `Nat` also finds lemmas stated
with `Nat.equal m n` (`Nat.equalRefl`), as on any type whose `==` instance
is a function of its own. A premise `A ↔ B` also matches lemmas that take
`A → B` and `B → A` as two premises (`Bool.eqOf`). When nothing matches as
written, a conclusion `A ∧ B` is searched a side at a time (`Nat.leMaxLeft`
and `Nat.leMaxRight` for `m ≤ max m n ∧ n ≤ max m n`; prove it with `Both`),
and an equation the other way round as well (use the lemma with
`.flipped`); a warning says so. A premise `a = b` where one side is a
hole (`?b`) is also searched with the premise dropped and the hole replaced
by the other side, listed after the results for the pattern as written:
`x = y → (x == y) = True` finds `DecEq.refl` (`(x == x) = True`) and `a = b →
a.absDiff b = 0` finds `Nat.absDiffSelf`; apply the lemma after `rewrite`
or `subst` with the premise. Equivalent conclusions that differ in shape
(`x ≠ 0` against `0 < x`, a `Bool` `= True` against an `↔`) are still not
matched: search for both forms.

**To find out what a function does, run `stitchwort doc NAME` before reading
its source** (`stitchwort doc List.filterMap`, `stitchwort doc Shape.scale` in
a project). It prints the header with its parameter names, the doc, the tests
and `…Example` theorems named after it (the quickest way to see how it is
called and what it returns), and its theorems, the rewrite rules first, with
the command that lists all. `stitchwort doc Option` or `stitchwort doc
Aoc.Year2024.Day06` lists a namespace's declarations with their summaries.
`--theorems 0` skips the check, so it is instant
([syntax.md](syntax.md#what-a-declaration-does-stitchwort-doc)). `stitchwort
search '"filterMap"'` ranks the declaration with that name first, then the
theorems that merely contain it.

**See the goal at any point with `stitchwort goal --at FILE:LINE[:COL]`.**
You don't need a `?` there: it prints the names in scope and `⊢` the goal at
that point of a finished or half-written proof (`expected T` in program
code). On a step it gives the goal before and after: put the point on each
rule of a `rewrite` chain in turn, on an arm's pattern, or on a `calc` line's
`_`, to follow the proof without editing the file; on an expression that
fails, it gives the goal it had to prove. `--json` gives the same for a
script (`context.step` has `before`, `after` and `rule`). Exit 2 means
nothing was checked there (a comment); a file of a project is read in the
project from any folder, taking about as long as `check` of the file
([syntax.md](syntax.md#the-goal-at-a-point-stitchwort-goal---at)).

**At a `?`, run `stitchwort search --at FILE:LINE` before writing a proof by
hand.** It lists the lemmas that close the goal there, as proofs to paste,
each checked by the kernel (`exact`, `withHypotheses`, `afterObligations`),
then those that apply leaving smaller goals, then rewrites with the goal each
leaves ([syntax.md](syntax.md#what-closes-this--stitchwort-search---at)):

```
stitchwort search --at proofs.sw:42        # the goal `?` on line 42
stitchwort search --at proofs.sw --goal 2  # the file's second goal
stitchwort search --at src/Aoc/Year2024/Day06/Proofs/Loops.sw:120  # in AoC
stitchwort search --at src/Rogue/Proofs/Reach.sw --goal 1          # in the roguelike
```

Where a tactic (`arithmetic`, `byComputing`, …) closes the goal, it leads the
output and only a few related lemmas follow (`--lemmas` lists them all); in
the lists, lemmas of the file's own namespace and std come before other
namespaces of the project.

Read its `applicable` results as next steps (`Nat.leOfEq a c ?` leaves
`a = c`). **In AoC and the roguelike, put a `?` where the proof goes and
run `search --at` on the file** (from any folder: the project is found from
the file's). It reads the goal in the file's namespace with its imports,
searches std and the project (not the theorem itself or what uses it), and
checks each closing proof pasted into the file. A project lemma the file
doesn't import comes as its full name (`Aoc.Year2024.Day23.Proofs.firstOfTwo a b`), with
the import that would shorten it. A warm check cache makes it about 2 s a goal (more where the namespace
takes long to check); in the AoC benchmark (search.md, "As built (stage 2b)")
it found the lemma the proof used for 11 of 28 one-lemma proofs (most misses
needed the goal's own definition unfolded first: try `rewrite` with its
equation, or a `stitchwort search` pattern on the unfolded form). Since stage
3, on 29 goals the AoC 2021 lanes met, it closes the goal with what the proof
used, or offers that as a step, for 27 (search.md, "As built (SW-993, stage 3
follow-ups)").

**When search doesn't offer a lemma you expected, ask why with
`STITCHWORT_SEARCH_EXPLAIN=NAME`.** Set it to any non-empty part of the
lemma's full name (`Nat.leTrans` or `leTrans`): each candidate whose full
path contains it prints `search explain: …` lines to stderr, one per stage
it passes or fails — considered, filtered out by the type index or skipped
in the relaxed pass; its conclusion unified with the goal or not (with the
goal and conclusion, each cut to 240 characters); plans built (count); and
for `search --at`, each plan's check (closed the goal, left goals, or the
error's code and first line). It covers pattern searches (`stitchwort
search`) and `search --at`; the value is read once per process and unset or
empty costs nothing ([testing.md](testing.md#debugging-environment-variables)).
For example, on a goal `a ≤ b + 1` from `h: a ≤ b`,
`STITCHWORT_SEARCH_EXPLAIN=Nat.leTrans stitchwort search --at probe.sw:3`
prints (trimmed):

```
search explain: Std.Nat.leTrans: considered as a candidate (candidates[108], pattern 1/1, tier unfiltered)
search explain: Std.Nat.leTrans: conclusion unification with the goal succeeded
...
search explain: Std.Nat.leTrans: looked up candidates[108], plans built: 2
search explain: Std.Nat.leTrans: plan `Std.Nat.leTrans a b (Succ b) h arithmetic` check closed the goal (afterObligations)
```

Before proving a batch of lemmas, or when tidying a namespace,
`stitchwort search --duplicates NAMESPACE` lists the theorems an existing
lemma (std's, or another project namespace's) already states, whole
statement for whole statement, so the theorem can be dropped or defined as
that lemma ([syntax.md](syntax.md), "Lemma search"). It is one cheap search
per theorem and exits 0 either way.

Paste a goal as it is printed (its lowercase variables become named holes).
Read `relation` first: an `instance` result's statement fits the pattern as
it stands; a `generalisation` or `commonInstance` one only fits once your
holes or its variables take some structure. A `relaxed pass` means nothing
naming everything the pattern names matched: read those results as weaker.
Grep is still the way to search by name, or by text a pattern can't say.
Std's theorems are top-level with their full name, in
`crates/elab/src/std/<Namespace>/*.sw`:

```
# by name: std names lemmas after what they're about (lengthAppend, modLess, addComm)
grep -rn "^theorem List\.length" crates/elab/src/std
grep -rnE "^theorem Nat\.[a-z]*[Mm]od" crates/elab/src/std

# by the shape of the conclusion (statements can run over several lines: add -A2)
grep -rnE "^theorem .*List\.length \(List\.append" crates/elab/src/std
grep -rn -A2 "^theorem Set\.contains" crates/elab/src/std

# a function's congruence lemmas (for rewrite and decreasing inside a callback)
grep -rn "^theorem List\.[A-Za-z]*Cong\b" crates/elab/src/std
```

A std lemma whose name ends in `Cong` is checked as a congruence lemma for
the function named by the rest of it: the test
`pinned_hashes::every_std_congruence_lemma_passes_validate_cong` in
`crates/driver/tests` strips the suffix and requires a function of that name
(or one of the five listed exceptions there); unless that function takes no
function parameter, it runs `validate_cong` (`crates/elab/src/congruence.rs`)
on the statement. That statement must take the function's parameters in
order, with each function parameter twice consecutively, then one premise
`(x…) → f1 x… = f2 x…` for each such parameter (the premises come after all
the parameters), and conclude `F … f1 … = F … f2 …` with the other
arguments the same:

```stitchwort
theorem List.mapCong ∀ (xs: List a) (f1 f2: a → b)
    (ef: ∀ (x: a) => f1 x = f2 x):
    List.map xs f1 = List.map xs f2
```

A lemma that isn't a congruence lemma for the function its name would name
must not end in `Cong`: name it otherwise, as `List.consEqOfEq` is (e.g.
`...EqOfEq`).

Then check how it's stated (argument order, implicit arguments, `[auto]`
premises) before using it. `Nat.addComm`, `Nat.addZero`, `Nat.modLess`,
`Nat.divModEq` and `List.lengthAppend` are the ones lanes reach for most.
If std lacks a lemma you needed, prove it in your namespace and list it in
the report as a std candidate (agentic-proving.md §5 A, about 40 items, is the largest category).

### Checking, auditing and testing a std lemma

Std is a folder of files (`crates/elab/src/std`), not a project, so the
commands that name a project's namespaces take a different form
([testing.md](testing.md#editing-the-standard-library), SW-2863). The
checkout's library is found from the binary, so they run from any folder;
`--std-dir DIR` names another copy.

- **Check the file** a lemma is in, with its path relative to the library:
  `stitchwort check --std Float/Theory.sw` (or `Std.Float.Theory`, or a
  folder, `Float`). It checks that file in full, proof bodies included, and
  the files it needs:

  ```
  checked 1 standard library file
  ```

  The cache is `.stitchwort/cache` in the current folder, as for `check`.

- **Audit a lemma by its full name**, from any folder, including a project's:
  `stitchwort audit Std.Float.Theory.absBelowOf`. With no findings it prints
  the summary alone (rule 3 asks for that line in the report); `--verbose`
  adds a line per theorem, with its axioms and search result:

  ```
  audited 1 theorem: 0 failed, 0 with warnings, 1 passed
  ```

- **Test a `test` block.** `check` checks the block's statement but doesn't
  run it, and a library file has no project to name, so copy the test into a
  scratch `.sw` file with an import of what it uses, and run
  `stitchwort test FILE`:

  ```
  import Std (Float, Int, Nat)

  test "abs" := Float.abs (-2.0) == 2.0
  ```

  ```
    ✓ abs  ran
  1 test(s): 1 passed, 0 failed (0 from the cache)
  ```

  `--only NAME` runs one test of the file. Tests are runtime checks of
  closed `Bool` expressions, not proofs.

## 6. Performance pitfalls

Checking compares terms by computing them. On unknown arguments, a cheap
program can be an enormous term.

- **Constants that unfold.** `(seed * 1103515245 + 12345) % 2147483648` on
  an unknown `seed`: `+` computes on both sides, and `%` would count the
  12345 down while checking (games/rogue/src/Rogue/Random.sw:11–14). The
  roguelike made `lcg` opaque for that reason. Whether it bites depends on
  the comparison: on a scratch file, `lcg seed < 2147483648` with `lcg`
  transparent checked in under a second. Watch any definition with a `%`
  or `/` by a large literal (`% 2147483648`, `% 16777216`) that proofs
  mention, and time the check.
- **A field read inside a lambda is a call.** `cave.height` is
  `cave.rows.length`, computed again whenever the lambda runs; hoist it into
  a `let` outside. In AoC 2021 day 15's run, moving `cave.height` out of the
  `level` lambda took the day from 31.7 s to 17.6 s (the AoC 2021 day 15
  notes, `aoc/NOTES-2021.md:3676`), and the proofs didn't change. Nothing
  warns about it, and hoisting by the compiler is parked (SW-1814).
- **Big normal forms.** A definition that is the whole search
  (`reachable`, day 18), a 130,321-element closed list (day 22), or a
  generator run under a handler (roguelike) is computed in full when a
  comparison isn't written identically: 10 s, more than 100 s, and
  `E-RESOURCE` respectively (aoc/NOTES-2024.md:5922–5924, 7272–7284;
  games/rogue/NOTES.md:283–305). Split the statement so the big term is a
  variable (§2, item 3), compare by name, or make it opaque.
- **A statement with no parameters is computed when it is declared.**
  `theorem t: countdown 0 N = countdown 0 N := byComputing` runs the whole
  loop before the proof is looked at: the kernel evaluates a closed
  statement in full. Measured 18 Dec 2026 on main's release binary
  (`countdown` counting down by `Succ`, `STITCHWORT_JOBS=2`): 1.07 s at
  N = 1,000,000, 10.2 s at N = 10,000,000, against 0.03 s for the same
  theorem with a parameter (`theorem t (k: Nat): countdown 0 k = countdown 0
  k`) or with no theorem at all. Glued kept types (D3680) did not change
  this. Give the theorem a parameter (state it for any count, as days
  usually do) or name the big value with a definition, and the call stays
  folded. Kept as is for now (D2448); the design and a patch that removes
  the cost are in [glued-closed-types.md](proposals/glued-closed-types.md).
- **Leave rules no open arguments you could give.** On a scratch file with
  an opaque `lcg`, `rewrite lcg.unfold then …` took 25 s to check, and
  `rewrite lcg.unfold seed then …` and `unfolding lcg` took 0.2 s each (run
  30 Oct 2026; which step took the time wasn't established).
  `STITCHWORT_REWRITE_METRICS=1` prints what each `rewrite` did.
- **When `opaque` is honest.** Make a definition opaque when its proofs
  need its *name* and its *properties*, not its computation: a hash, a
  random generator, a search whose result is described by a spec. Then:
  `rewrite f.unfold x then …` takes one step into it; `unfolding f` after a
  theorem's type opens it for that theorem only
  ([syntax.md](syntax.md#opaque-definitions)). It is honest when the
  comment says why and the report mentions it. It is not honest when it
  hides a definition so that a goal "can't be computed" into something
  false-looking: opacity never makes a false statement provable, but it can
  make a proof depend on a property you then never prove. If proofs need
  to unfold it everywhere, it shouldn't be opaque.
- **State facts about a `{Fail}` function through a named wrapper.**
  `Fail.toResult (() => x.traverse on) = Ok …` written inline is elaborated
  wrongly: the thunk's computation is wrapped as a value, so the right side
  comes out `Ok (Done …)`. Define a small wrapper,
  `def runExpr (on: Steps) (input: Expr): Result (Expr) Text :=
  Fail.toResult (() => input.traverse on)`, and state the facts about
  `runExpr`; that is how `exprOk` is stated just below it in
  `tools/fmt/src/Fmt/Walk.sw`. `tools/fmt/src/Fmt/MeaningProofs.sw` keeps
  its inline `Fail.toResult` statement against a named pure result
  (`declBindersAgree`, with `dropDeclBindersPure`).
- **A `{Fail}` step that never fails.** A step declared `{Fail}` whose body
  never fails won't evaluate under `Fail.toResult`, and `cases` hits its
  64-case budget on it; declare the step pure (no `{Fail}`). `mergeHeader`
  and `mergeBinding` in `tools/fmt/src/Fmt/Passes.sw` are pure for this
  reason.
- **Time it.** `time stitchwort check --no-cache NAMESPACE`. A proof
  namespace taking several seconds cold has something unfolding; halving
  the file (or replacing proofs with `?`) finds it. On day 23 one 100-line
  theorem took 16 s; split into lemmas, 2 s (aoc/NOTES-2024.md:7689).
  `stitchwort check --no-cache --timings NAMESPACE` prints, after the
  check, a table per namespace (a cached one is marked `(cached)`) and one
  of the declarations checked: elaboration, kernel and total milliseconds,
  evaluation steps and term nodes, slowest first, the 20 slowest by default
  (`--timings=50` for 50, `--timings=all` for every one; std's own
  declarations are in the table too). Its `components:` line counts what
  was elaborated against what came from the check cache, so an edit's
  rechecking shows at a glance. The theorem at the top is the one to
  split. A namespace the cache answers for has no rows, so add
  `--no-cache`.

### Keeping proofs cheap to check

Readability comes first (Matt, 22 Nov 2026: don't heavily distort proofs
to make them cheap to check). Reshape a proof for speed only when it is
measurably slow (a second or more in `--timings`) and the reshaped proof
reads at least as well; a side fact named as a lemma usually reads
better. Where the fix would make the proof harder to read, fix the checker
instead: SW-4629 made the elaborator take a destructuring `let` over a
proof as projections, so `let (a, b) := h` stays the way to write it.

A `match` on anything but a variable, and a destructuring `let (a, b) :=
h` (which is a `match`), generalise over every hypothesis in scope, so each
one's type is read back again. That is harmless while hypotheses are small.
Once a hypothesis names a concrete declaration whose printed leaves compute
(`Definition [] header …`, 1M nodes), every nested `match`, `rewrite` and
refinement re-reads them: `standsEachFile` took 36 s and 475M steps, and
five more `tools/fmt` proofs 312M steps together (SW-4611, SW-4619). After
the reshapes below: 16 ms and 0.17M steps, and 1.9M for the five, lemmas
included.

- **Prove a side fact as a lemma over the small value it is about.** The
  lemma is checked in a small context and the big proof applies it.
- **A `∧` or a record of proofs: write `let (a, b) := h`.** Since SW-4629
  the elaborator takes it as projections, which don't re-read the context;
  writing `h.left`, `h.1` by hand is no longer needed for speed.
- **A `rewrite` that names a big computed term** (`decl.leaves`) goes in a
  lemma that takes that term as a variable.
- **An `∃` has no projection into a `Prop`.** Its elimination is a `match`,
  so state the rest of the proof as a lemma that takes the witness and its
  property as arguments, and apply the lemma to the `∃` (continuation
  style). `atomHung` and `unaryHung` still pay for this.

```
-- slow: the nested match reads back `stood`, `within`, … for each arm
theorem aboveTop (stood: Stood decl) (within: Within decl):
    decl.header.keyword.above = Blank :=
  let (known, _) := stood
  match decl.header.keyword.above with
    | … => …

-- cheap: only `Comments` is in scope
theorem toppedAboveRead (comments: Comments): … := …
theorem aboveTop (stood: Stood decl) (within: Within decl):
    decl.header.keyword.above = Blank :=
  toppedAboveRead decl.header.keyword stood.left
```

Whether a particular step is costly is found by measuring, not by
guessing:

1. `STITCHWORT_STEP_PHASES=1 STITCHWORT_BIG_READBACK=200000 stitchwort check
   NS --no-project-cache --only NS.NAME --timings=all` (release build).
   `STITCHWORT_BIG_READBACK=<nodes>` prints each read-back over that size
   with the source line and text of the expression being elaborated
   (`at:`, then `inside:`): look for the `match`, `let` or `rewrite`.
   `STEP_PHASES` splits a declaration's steps into read-back and the rest.
2. `--only` still checks the declaration's whole dependency cone, which can
   take minutes cold. `--timings` without `=all` lists only the 20 slowest,
   so a proof that became cheap vanishes from it: use `=all` to compare.
3. Compare steps, which are exact, not times, which move with load.

Splitting a slow lemma's leaves into per-case step lemmas did not help
std's `Parse` reify lemmas (SW-4615): each step lemma had to unfold the
same large handler to rewrite in it, costing 10.5M steps in all against 1.6M
saved, about 5% on `runFromLabelWholeFromOkTree`. Lifting pays only when
the lemma's context is smaller than the original's, as above; where the cost
is the unfolded hypothesis itself, keep that term abstract and rewrite with
small equations about it.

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
