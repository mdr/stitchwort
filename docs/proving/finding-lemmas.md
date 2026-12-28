# Finding lemmas

Part of the [proving guide](../proving-guide.md).

Std has about 7,600 theorems (`grep -rhoE "^theorem [A-Za-z.]+"
crates/elab/src/std | wc -l` counts 7618). Our lanes twice rewrote lemmas
std already had, and found others only by grepping (aoc/NOTES-2024.md:373,
7934–7937). Search by type before writing a lemma: `stitchwort search`
finds std's and the project's theorems (and functions) by the shape of their
statement, and says what to import
([syntax.md](../syntax.md#lemma-search-stitchwort-search)):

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
with the premise. Equivalent conclusions that differ in shape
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
([syntax.md](../syntax.md#what-a-declaration-does-stitchwort-doc)). `stitchwort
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
([syntax.md](../syntax.md#the-goal-at-a-point-stitchwort-goal---at)).

**At a `?`, run `stitchwort search --at FILE:LINE` before writing a proof by
hand.** It lists the lemmas that close the goal there, as proofs to paste,
each checked by the kernel (`exact`, `withHypotheses`, `afterObligations`),
then those that apply leaving smaller goals, then rewrites with the goal each
leaves ([syntax.md](../syntax.md#what-closes-this--stitchwort-search---at)):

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
empty costs nothing ([testing.md](../testing.md#debugging-environment-variables)).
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
that lemma ([syntax.md](../syntax.md), "Lemma search"). It is one cheap search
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

Then check how it's stated (argument order, implicit arguments, `[auto]`
premises) before using it. `Nat.addComm`, `Nat.addZero`, `Nat.modLess`,
`Nat.divModEq` and `List.lengthAppend` are the ones lanes reach for most.
If std lacks a lemma you needed, prove it in your namespace and list it in
the report as a std candidate (agentic-proving.md §5 A, about 40 items, is the largest category).
