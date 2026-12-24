# A statement that is a `match` or an `if` (SW-8198)

**Status:** a question for Matt, 24 December 2026. Nothing here is built, beyond a trial on the branch `lane/SW-8198-count`. What SW-8048 built (the note on a failed proof, and the retry as propositions) is in place.

**The problem.** These two theorems differ only in which case has the `∧`:

```
theorem andInOpen ∀ (door: Door):
    match door with
      | Open => next door = Shut ∧ next (next door) = door
      | Shut => next door = Open := …

theorem andInShut ∀ (door: Door):
    match door with
      | Open => next door = Shut
      | Shut => next door = Open ∧ next (next door) = door := …
```

The second states equations. The first says that a `Bool` is `True`: each `=` in it is the test `==`. The case checked first decides (first in the type's order, not as written), and `p ∧ q` with nothing expected is a `Bool` when both sides can be decided. So `(andInShut Shut).left` is a proof of an equation, while `(andInOpen Open).left` is a proof of `Shut == Shut`, which needs `.read` to be used as one. With a variable in it the test may not compute at all: a newcomer's `after = library` became `library == library`, which `byComputing` can't prove, though it proves the equation ([library-loans.md](../reviews/library-loans.md), finding 6).

**The rule.** In a declaration's own type, where a `match` or an `if` is a whole statement (or a whole hypothesis of one) and an arm has an `=` or a `≠` (also under `∧`, `∨`, `¬`, brackets, or a nested `match` or `if`), every arm is a proposition. An arm that is a `Bool`, such as `isOpen after`, then says `isOpen after = True`, as it does beside an `∧` today. A statement whose arms have no `=` or `≠` keeps today's reading, and so do bodies, conditions and tests.

**What changes.** Counted by reading the syntax of every declaration's type, then tracing each place found through the checker, with and without the rule:

| Where | Whole statements and hypotheses with such an arm | Read as a `Bool` today | Of those, check unchanged with the rule | Need another proof |
|---|---:|---:|---:|---:|
| std | 0 | 0 | 0 | 0 |
| aoc | 0 | 0 | 0 | 0 |
| games/rogue | 0 | 0 | 0 | 0 |
| tools/fmt | 0 | 0 | 0 | 0 |
| docs/guide/examples | 0 | 0 | 0 | 0 |
| docs/reviews | 0 | 0 | 0 | 0 |
| examples/accept | 4 | 0 | 0 | 0 |
| examples/reject | 4 | 2 | 0 | 2 |

The two are in `statement-match-read-as-bool.sw`, which shows the problem: their proofs fail today and fail with the rule, for another reason, and the obvious proof then works. Of the four in examples/accept, two are propositions only by SW-8048's retry. Two more statements, both in examples, say `(match … : Prop)` already. Where our own code states cases, it is somewhere a proposition is expected already: a `def … : Prop`, or a function given to `Effect.Always`. Statements inside proofs (a `let` with a type, a local `theorem`) weren't traced; a text search found none with such an arm.

**What it costs.** An arm with an `∧` is proved with its two parts, where the test needed one computation. No proof in the repo changes, so these are from the two failing examples and a probe:

| Statement | Proof today | With the rule |
|---|---|---|
| `andInOpen`, case `Open` | `byComputing` | `Both byComputing byComputing` |
| `andInOpen`, whole | `cases` | `cases` |
| `lendLeaves`, case `Succ k` | `byComputing` and `Both …` both fail | `Both byComputing byComputing` |

`Both byComputing byComputing` proves `andInOpen` under both readings. Someone who wants the test must write it, `(match … with …) = True`, or `==` in the arms.

**Other ways out.**

- *A hint* where such a statement is read as a `Bool`. It would tell the author when the proof succeeds too, which today's note doesn't. But the meaning would still turn on the order of the cases.
- *Ask for a type*: refuse the statement until it says `: Prop` or `= True`. Nothing is guessed, but everyone writes the longer form to get what `=` already says.
- *Propositions whatever the arms are*, `=` or not. Simpler to say, but an `if c then a else b` of `Bool`s has a documented meaning (`(if c then a else b) = True`) that this would change. Not counted.

**Recommendation: the rule.** `=` in a statement would then mean an equation wherever the statement branches, the order of the cases would stop mattering, and nothing in the repo needs a new proof but the example of the problem. It replaces SW-8048's retry for these statements, and most of the need for its note. The part of the documentation that says the first arm decides would go.
