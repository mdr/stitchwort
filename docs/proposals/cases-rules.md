# `cases` and a rule for everything

**Status:** design note, 24 December 2026 (SW-8265). Nothing is built. It adds
no syntax, and there is no question for Matt.

**[run]** means checked that day with the batch 53 compiler and this branch's
library; the files are in [reviews/SW-8265](../reviews/SW-8265/). **[read]** is
from the source named. **[estimate]** has nothing run behind it.

## In plain words

**The problem.** The lending library has a rule: no book is on two open loans.
We want to prove that lending a book keeps it. Where the desk refuses (no such
book, or it is already out), nothing changed, so the rule held before and holds
now. But `cases` can't say so: the rule is about *every* book, and `cases` never
applies such a rule to the one book the case is about.

**What we found.** The proof can be written today. `byFacts` applies such rules,
and `cases … then byFacts` puts the two together. What stopped the earlier
attempts was something else: plain `cases` opens up the database write and splits
on each of its checks, and runs out of steps. Told which four values to split on,
it finishes in nine cases.

**The change.** One gap makes that proof clumsier than it should be, and it has
nothing to do with databases. In the case `p n = False`, `byFacts` says "its
premise `p n = False` wasn't proved". It doesn't look at the fact that made the
case. It should.

**What it should do.** A lemma about a saved loan can be given by name,
`byFacts [savedLoan]`, without a line that first applies it by hand. No new
words, and nothing accepted today is refused.

## 1. Do the proofs close by hand?

**Yes, both, with no change to the program** [run].

| Proof | File, theorem | Result | CPU, whole run |
|---|---|---|---|
| A `match` on each decision, `before book` in each refusal | `Hand`, `handEachDecision` | checks | 1.8 s |
| The same, the last arm by `byFacts [oneMoreLoan, noOpenLoans, Bool.notFalse]` | `Leaf`, `leafFacts` | checks | 1.6 s |
| Four values named, then `cases … then byFacts` | `Short`, `namedLetsRule` | checks: 31 cases, 13.7 million steps | 2.7 s |
| The same for `lend`, the rule stated whole | `Whole`, `lendWhole` | checks: 9 cases, 6.0 million steps | 1.9 s |
| The same for a return | `Whole`, `returnWhole` | checks: 5 cases, 2.9 million steps | 1.5 s |

The short form, which checks today:

```
theorem lendWhole ∀ (library: Library) (way: Sql.Way) (book reader today: Nat) (before: library.OneLoanEach):
    (Sql.onModel library way (() => Fail.toResult (() => Throw.toResult (() => lend book reader today)))).fst.OneLoanEach :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        let known := (Books.table.all |> .whereIs (.id) book).any.value library
        let member := (Readers.table.all |> .whereIs (.id) reader).any.value library
        let out := (openOf book).any.value library
        let lent: Loan := { … }
        let saving := (Loans.table.insert lent).apply library
        let rule := after asked => savedLoanKeeps library after lent asked before
        cases known, member, out, saving then byFacts
```

`savedLoanKeeps` is a three-line lemma: after a saved loan of a book with no open
loan, no book is on two. It rests on `noOpenLoans`, which is an induction over
the loans. **No way of applying `before` replaces that lemma**: `cases` does no
induction, so the case where the loan is saved always needs it.

Two things to notice:

- **Stated whole, the rule needs no instance.** With the goal `….OneLoanEach`
  rather than `(….openLoans book).length ≤ 1`, a refusal's goal *is* `before`, and
  `cases` closes it by hypothesis. That is 9 cases instead of 31.
- **Stated for one book, `byFacts` applies `before` to it.** So the ticket's
  wish, "use the rule at the book", is already `then byFacts`.

### What doesn't close, and why

| Attempt on the opened handler | Result [run] |
|---|---|
| `cases` | out of steps |
| `let here := before book`, then `cases` | out of steps |
| `cases then before book`; `cases then byFacts`; with the lemmas listed | out of steps |
| Three decisions by hand, then each of these for the write | out of steps, 8 to 31 cases into the write |
| `cases saving then …`, the three reads not named | out of steps |

The ones that get furthest run out inside the write, not for want of `before`. `cases` splits the
*innermost* value the goal waits for, so it doesn't split "was the loan saved?" but
what that is computed from: whether the loans are empty, whether each of four
numbers fits its column, whether the new number is in use, whether the key was
kept, whether each link is present. SW-8215's handover counts 30 cases before the limit, at
about 1.5 million steps each.

The compiler I had is older than SW-8215, so a plain split costs more here
than it does on this branch. Whether plain `cases` would close every case with no
limit is therefore **not known**; the proofs above don't depend on it.

## 2. The gap, without a database

```
theorem named ∀ (p: Nat → Bool) (q: Nat → Prop) (n: Nat) (lemma: ∀ (m: Nat) => p m = False → q m)
    (other: p n = True → q n): q n :=
  let b := p n
  cases b then byFacts
```

fails [run, `Mini`]:

```
lemma: (m: Nat) → p m = False → q m
  its premise `p n = False` wasn't proved
Note 3: in the case p n = False, this is what the term after `then` gave
```

`match h: p n with | True => byFacts | False => byFacts` checks. So does the
`cases` if `let here := lemma n` comes first, since the split then rewrites
`here` to `False = False → q n`. That is why the proof above needs its `rule` line.

The cause [read]: each split binds its equation under a name starting with `%`
(`%case1`), and `byFacts` skips every hypothesis with such a name
(`crates/elab/src/facts.rs:329`). It is the same for plain `cases then byFacts`.

**What the fix would give the lending proof** [run, `Sim`, the splits written as
`match`es with named equations, which `byFacts` does see]:

| Listed | Result |
|---|---|
| `byFacts [savedFirst]`: the lemma asks "was it saved?" first, then "was the book free?" | checks |
| `byFacts [savedLast library _ lent]`: the other order, applied to the loan | checks |
| `byFacts [savedLast]`: the other order, bare | fails |

The last fails because premises are proved in the order written. "The book of some
loan was free" comes first, when nothing yet says which loan. The next premise
would have said.

## 3. How often is a rule applied by hand?

`count.py` looks for a hypothesis of the theorem, applied to arguments, either in
`cases … then rule x` or in a `let` with `cases`, `byFacts` or `arithmetic` in the
next four lines. The `let` column is an upper bound: some of what it counts takes
a pair apart, or goes to another lemma.

| | Files | Uses of `cases` | `cases then rule x` | `let` before a closer |
|---|---|---|---|---|
| `aoc/src` | 813 | 415 | 0 | 23 |
| `tools/fmt` | 197 | 542 | 1 | 7 |
| library | 297 | 286 | 0 | 13 |
| `games/rogue` | 29 | 1 | 0 | 0 |
| `examples/accept` | 1,292 | 261 | 3 | 1 |
| library-loans | 7 | 8 | 1 | 1 |

- library-loans: `cases then before book`; `let one := apart book`, then `arithmetic`.
- `tools/fmt`, `freeReady`: `cases edge then free first`.
- library, `List.distinctOfCounts`: `let here := counts x`.

So about 50 places at most beside 1,500 uses of `cases`, each one short line that
says which instance is meant. In `sql-keeps.sw` and the workshop the handler proofs
never need it: they state the rule whole, and each refusal is `before`.

Both newcomers' database proofs do apply their rule by hand, but in an arm of a
`match`, not to feed `cases`: `| Inr old => before f old` (`Race/Proofs.sw`),
`| Inr oldA, Inr oldB => before.apart a oldA b oldB differ (…)` (`Desk/Rules.sw`).
The workshop's `before j old wasDone` is the same. All are lemmas about a write.

**There is no case for a search inside `cases`.**

`cases … then byFacts` on one line is in one example and nowhere in the
library, AoC, `tools/fmt` or the roguelike. The pair that solves this isn't known.

## 4. How others choose instances

- **Lean's `grind`** matches patterns. A rule is instantiated when a term in the
  problem matches a pattern taken from its statement
  ([reference, E-matching](https://lean-lang.org/doc/reference/latest/The--grind--tactic/E___matching/)).
  Local `∀` facts get patterns too, "very general" ones (Lean 4.35.0,
  `Lean/Meta/Tactic/Grind/ForallProp.lean`). It has to be held back: 5 rounds
  before each split, 1,000 instances and 9 splits a branch (`Init/Grind/Config.lean`).
- **Lean's `aesop`** lets the author name the rule: `add` takes a term that "may
  involve hypotheses from the goal", and a `forward` rule adds its conclusion when
  hypotheses matching its premises are found
  ([README](https://github.com/leanprover-community/aesop/blob/master/README.md)).
- **Isabelle** calls using a `∀` fact *unsafe*: used once it is lost, and kept "it
  is prone to looping". `blast` bounds the unsafe steps, trying 0 and rising to 20;
  `auto` calls it with 4 ([Isar reference, `Generic.thy`](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/Doc/Isar_Ref/Generic.thy)).
- **Dafny** instantiates "only when it can find an expression that matches the
  provided trigger" ([reference, 11.6.3](https://github.com/dafny-lang/dafny/blob/master/docs/DafnyRef/Attributes.md)),
  chosen by the tool unless written. Its
  [FAQ](https://dafny.org/dafny/HowToFAQ/FAQTriggers) advises against writing them.

All four have a bound on instances, and need one. `byFacts` is on the careful side
already: it works back from the goal, three deep, 200 attempts, and never guesses.

## 5. The options

| | Accepts | Costs and breaks |
|---|---|---|
| **A. `byFacts` sees the case's own equation** (recommended) | Lemmas and local rules whose premise is what the case says | About 40 lines. Tried only where `byFacts` failed, so proofs found today keep their terms |
| **B. `cases … using before`** | What `cases then byFacts [before]` does | A new word for something that exists. Doesn't touch the real obstacle |
| **C. `cases` finds instances itself** | The refusals, without `then byFacts` | A search in every open case of 1,500 uses, a bound to tune, and "`cases` never applies a `∀`" is no longer true. It still runs out in the write |
| **D. A library lemma form** | Handlers of one shape | `insertSaved`, `setSaved` and `Sql.keeps` are there. The missing lemma is about loans, not databases |
| **E. `cases` stops at a named call** (`apply`), instead of its innermost test | `cases then byFacts [savedLoan]` with no `let`s | The largest gain in brevity: it removes the five lines that repeat the handler. But which calls to stop at is a design of its own, and changes which value `cases` splits |

**Recommended: A, then the messages and the guide.** E is worth a note of its own
only if people find the `let` lines a burden once the recipe is written down.

## 6. The order of splits

**Leave it.** The goal's own `<= 1` is not split too early where the handler is
open: there every attempt starts with what the handler asks. It was first in ProbeD
only because the transaction was sealed. Its next try splits `lend …` as
data, which leads nowhere [run, `sealedCases`]. Waiting would gain nothing: the
cure is `Sql.Closed.aroundIs`. Where the order matters, `cases a, b` sets it, and a
rule stated whole has no `<= 1` to split.

## 7. Stages

| Stage | What | Agent time [estimate] |
|---|---|---|
| 1 | `byFacts` sees the case's equation | 40 min, and a review |
| 2 | A premise that would leave an unknown open waits for one that settles it | 40 min |
| 3 | Messages and guide | 30 min |

**Stage 1.** Where the search fails and `%case` equations are in scope, search
again with them added, the latest copy of each only. To keep what is accepted:

- the second search runs only after a failure, and not where the goal holds an unknown;
- its steps don't count towards `cases`' 20 million, and have a small limit of their
  own. Running out of it is the first search's failure, not a new error;
- it may close a case `cases` would have split, which makes fewer cases, not more;
- `--expand-facts` lists such a call as not expanded: the equation has no name a
  person can write. The error message is the first search's, plus the equation.

Tests: `named`, `plainIf`, `namedIf` and `namedListed` of `Mini` as an accept
example; a reject example whose message lists the equation among the facts; and
`lendWhole` with `byFacts [savedFirst]`, without its `rule` line.

**Stage 2.** Same rule: only where the written order failed. Test: `simLast`.

**Stage 3.** `E-CASES-BUDGET` advises "split by hand with `match`"; it should also
offer naming the values: `let saved := …`, then `cases saved then …`. `cases then ?`
should show the case's equation, which it leaves out today. The guide's database
chapter gets the recipe: open the transaction, name what the handler decides,
state the rule whole, `cases … then byFacts`.

## 8. What was not measured

- Any of this with SW-8215's faster survey: no compiler with it was at hand. The
  named splits should cost no more there [estimate].
- Whether stage 1 changes a hash. Proofs that `byFacts` finds today are untouched
  by design. A `cases then byFacts` that went on to split after a failure may now
  close sooner and change its term.
