# Deferred scrutinees: a `match` on two decisions the program makes in turn

**Status:** a paper with measurements (SW-7835, 24 December 2026, Fable),
following SW-7751. Nothing in the compiler or the library is changed.
**Recommendation: don't build it.** `cases` already proves the theorem
that raised the question, in one word (§5).

Labels: **[run]** run today with the compiler of `lane/SW-7751`
(fd19f47943); the programs are in
[deferred-scrutinees/](deferred-scrutinees/). **[read]** from this
repository. **[guess]** nothing run behind it.

## 0. The problem

```
def sum (a b: Nat): Option Nat :=
  let Some x := half a else None
  let Some y := small b else None
  Some (x + y)

theorem atOnce ∀ (a b total: Nat) (got: sum a b = Some total): 0 < total + 1 :=
  match half a, small b with
    | Some x, Some y => arithmetic
```

fails: `E-NONEXHAUSTIVE`, "no alternative of this `match` matches `Some _,
None`", and `W-MATCH-NOT-FOUND` for `small b` **[run]**
(`examples/reject/match-two-decisions-at-once.sw`). A `match` looks for all
its expressions before deciding any (`lifted`, `generalised` in
`crates/elab/src/matching.rs` **[read]**), and `small b` is inside the
helper function that `sum`'s first `let … else` became: `got` shows it
only once `half a` is `Some x` and the helper computes. Nested, one `match`
in the other's arm, it checks, and both `None` cases are dropped as
impossible **[run]**. Since SW-7751 the warning says to nest.

The rule considered here ("option A" of SW-7751's report): hold back an
expression that isn't found, and look for it again once the others are
decided.

## 1. When an expression is held back, and where it is looked for again

- **Held back:** an expression scrutinee of a `match` whose goal is a
  proposition, for which the first search finds no occurrence in the goal
  or in any hypothesis (exactly where `not_found` would build its warning
  today: not a proof, not a variable, not one left uncomputed, no unknown
  in the goal), **and** some other expression of the same `match` was
  found. With nothing found there is nothing whose decision could uncover
  it, and the `match` stays as it is.
- **Looked for again:** the expressions that were found are decided first,
  in the order written; then, in each branch of the case tree where the
  alternatives still test the held-back column, the same search runs over
  that branch's refined goal and hypotheses, and what it finds is
  generalised there, as a `match` written in that arm would be. Several
  held-back expressions go in the order written, each after the one
  before.
- **Not looked for:** in a branch whose remaining alternatives have only
  `_` or a variable in that column (`| None, _ =>`). Nothing is split, so
  nothing is generalised, and the branch is as today.
- **Still not found** in a branch: as today, the split happens with the
  goal unchanged, and the warning is given under today's conditions.

So `match half a, small b` and `match small b, half a` both become the
nested form on `half a` then `small b`. Today the second fails the same
way with the columns swapped, missing `None, _` **[run]**
([workarounds.sw](deferred-scrutinees/workarounds.sw), `reversed`).

## 2. Matches that check today with an expression not found

Such a `match` checks today with every arm's goal unchanged by that
expression. Under the rule, in each branch where the expression turns up
once the others are decided, the arm's goal and hypotheses have the
pattern in its place. Two consequences:

- **The term changes**, so the hash moves, for every such theorem whose
  expression turns up later.
- **An arm can stop checking.** An arm written against the unrefined
  hypothesis may `rewrite` with a rule that mentions the expression, which
  then finds nothing (`E-REWRITE-NOTHING`; the proving guide already
  describes this for a named `match`, `rewrite-refined-by-match.sw`
  **[read]**). `atOnceNamed` in
  [workarounds.sw](deferred-scrutinees/workarounds.sw) is such a proof: its
  `| Some x, None => rewrite s at got then cases` works today **[run]** and
  under the rule that arm would be an impossible case with a `rewrite` that
  finds nothing **[guess]**.

**The list.** How complete it is, plainly:

| Tree | Recorded `W-MATCH-NOT-FOUND` | Matches on several scrutinees | At risk |
|---|---|---|---|
| `docs/guide` | none **[read]** | 8 lines, read one by one: variables, tuples or programs | none: complete |
| `games/rogue` | none **[read]** | 7 lines, read one by one: all on variables and hypotheses by name | none found; a `let`'s name counts as an expression, so "complete" only as far as reading goes |
| std | none **[read]** | about 53 lines in 31 files with two written expressions | **not known** |
| `aoc/` | none in `.sw`; `aoc/NOTES-2024.md` mentions the code | about 38 lines in 30 files | **not known** |
| `tools/fmt` | none **[read]** | about 72 lines in 40 files | **not known** |

The counts are from a `git grep` for `match e1 …, e2 … with` on one line
with neither side a bare name; it misses a `match` split over lines and
counts some programs. The warning is only given when an arm fails or a
named equation goes unused, and these trees check clean, so every program
at risk is silent today: no snapshot, baseline or expected-warning file
can list them **[read]**, and `STITCHWORT_TRACE_MATCH` prints a
several-expression attempt (`attempt … on half a (as h), small b (as s)`)
but not which expressions were found **[run]**. Checking 100 files one at
a time would not have told me either. **The list for std, `aoc/` and
`tools/fmt` is to be confirmed**: it needs one line added to the trace
(what `not_found` computed, whether or not it warns) and one traced check
of each tree on Overmind; Overmind's whole check tonight prints only
warnings, so it can confirm that no *named, unused* case exists and
nothing more. About 15 agent minutes plus the runs **[guess]**.

**Only where an arm or coverage fails?** That is option B, whatever it is
called: the trigger is a first attempt that failed, so the `match` is
elaborated twice and what it means depends on whether its arms checked.
It is the only version that moves no hash. The compiler does have
precedent for it: the hidden equation is added on a second try after the
arms fail (`with_hidden_equation`), and a copied clause lambda is
recognised only then (`docs/syntax.md` **[read]**). So B is buildable in
the house style; its cost is a second reading of every failing
several-expression `match`, and one more "it depends on a retry" rule to
explain.

## 3. Coverage

Under the rule the missing cases are those of the nested form: a branch
for a held-back column exists only under the constructors of the earlier
columns where the alternatives test it, and a case whose refined
hypothesis can't hold is dropped there. For `sum`: `None, _` is dropped
by `got: None = Some total` (as today, **[run]**: the arm is
`W-UNREACHABLE`), and under `Some x`, `None` is dropped by the same
hypothesis once `small b` is found and replaced. Only `Some x, Some y`
is asked for. Where the expression is still not found in a branch, the
cases asked for are today's.

A later column whose **type** mentions an earlier one is refused today
(`E-MATCH-MOTIVE`, "the type of one scrutinee of this `match` mentions
another"; `match-refinement.md` §2.7 **[read]**). The rule doesn't touch
that: it holds back on "not found", not on dependency. Deciding the
columns in order would be the natural fix for that too, and is a larger
design than this one.

## 4. Named equations

Today, `match h: half a, s: small b with` binds both equations in every
arm, about the expressions as written: `h: half a = Some x`, `s: small b =
Some y`; in `| None, _` it is `s: small b = s✝`, with a variable nobody
wrote **[run]** ([small.sw](deferred-scrutinees/small.sw), `namedAtOnce`).
Under the rule they would be the same statements, bound where each column
is decided, so an arm sees the same names with the same types. The one
difference is the branch that never tests the held-back column: there is
no split, so `s` would be bound as `small b = s✝` over a fresh variable as
today, or not at all. Binding it as today keeps every arm's names; I'd do
that.

## 5. `cases`

`cases` splits what the goal or a hypothesis is stuck on, innermost
first, and goes on in each case, so it takes decisions in the program's
order by construction. It has nothing to hold back, and needs no rule.

**It already does what the author wanted in the guide's service.**

```
theorem quoteNeverOver ∀ (ask: Ask) (given: Quote)
    (answered: Throw.toResult (() => quote ask) = Ok given):
    given.pence ≤ 4750 :=
  cases
```

checks **[run]** ([quotes-cases.sw](deferred-scrutinees/quotes-cases.sw),
the guide's `quotes.sw` with this one proof replaced). So does the small
program: `theorem byCases … : total < a + 10 := cases`, and with the bound
made false (`a + 9`) it fails with the case it couldn't close, "by the
splits `(a % 2).equal 0 = True`, `(b <= 9) = True`", and "`total` is
replaced by `a / 2 + b`" **[run]**. `cases then arithmetic` works where
the author wants to give the arm's proof **[run]**.

Why the guide nests two matches instead: chapter 12's proof was committed
at 21:40 on 23 December (d9333bb961); `cases` on `Weight.parse`'s `if h:`
failed then with `E-MATCH-MOTIVE` (`proving-through-handlers.md`, finding
4), and that was fixed by SW-7719, merged at 22:17 (d9bf2e7b0f)
**[read]**. The nested form is a workaround for a bug that lasted 37
minutes longer than the chapter took to write.

The neighbours don't change this. SW-7729 (`cases` splits a helper that
can only stop by its outcome) is for a helper under several handlers,
where `cases` runs out of budget before reaching the question; `quote`
isn't that, and `cases` closes it. SW-7802 (`cases` opens a call that is
the same on both sides) is a budget fix. Both make `cases` the tool for
more of these proofs, not fewer.

Plain `cases` never calls `Tariff.neverOver`: it proves the bound again
in each case. `cases then Tariff.neverOver _ _` checks too **[run]**
([quotes-cases-then.sw](deferred-scrutinees/quotes-cases-then.sw)), which
reads as the page wants: split as the handler does, and the first theorem
finishes it. The check doesn't show whether the lemma is what closed the
case or `cases` closed it some other way after trying it; the lane that
edits the chapter should look (`STITCHWORT_TRACE_MATCH`, or a lemma that
can't be right). I did not isolate the proofs' costs: a first check of the
whole file took 46 s with the one-`match` form that fails and 56 s with
`cases`, at load 12 to 15, nearly all of it the rest of the file
**[run]**, so not comparable.

## 6. What I recommend

**Don't build A.** The friction it answers has three answers already:
`cases` (one word), nesting (which the warning now says), and one `match`
with both equations named and every case written. A would move hashes
and can break proofs in a population nobody can list today (§2), to save
an author one line of indentation in a proof that `cases` writes for
them.

Do instead, small:

1. Chapter 12 proves `quoteNeverOver` with `cases` (or keeps the nested
   form to show the handler's decisions, and says `cases` does it too).
2. The `W-MATCH-NOT-FOUND` note added by SW-7751 also names `cases`.
3. `E-NONEXHAUSTIVE` is printed before the warning that explains it and
   suggests adding the impossible case; the order or the suggestion should
   change when the same `match` has a not-found expression (SW-7751's
   finding 1).

**D-question for Matt (one):** *Chapter 12's handler proof: `cases`, or
the two nested matches with a line saying `cases` does it too?*
Recommendation: `cases then Tariff.neverOver _ _`, which checks (§5),
with a sentence that `cases` took the handler's two decisions itself; the
page's point is "the same can be said of the handler", and the shortest
true proof makes it best.

**If A is wanted anyway:** the trace line and the three traced runs first
(15 agent minutes plus Overmind), then the build: 150 to 240 agent
minutes on Opus **[guess]** (the case tree gets a search and a
generalisation at an inner node; equations and the warning move with
it), with the kernel-terms review after. Option B instead: 90 to 150
minutes **[guess]**, no hash moves.
