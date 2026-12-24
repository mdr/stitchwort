# Review: lane/SW-8186 (SW-8186, SW-8187, SW-8182)

Commits d83ad1cf04, d8f368f62c, 70da70161b on batch 50. 24 December 2026.

**[run]** means I ran it with the batch-50 compiler against the lane's std; **[read]** means read in the
code; **[reasoning]** means my own argument, checked against nothing.

## Verdict

**Merge after one fix to words (finding 1).** The definitions are right. With `Sql.keeps` and
`Sql.keepsThroughFailures` I could not prove a handler that breaks its rule on PostgreSQL, except by
the two routes the lane itself documents as outside the theorems (an author's own `Sql` handler, a
record made by hand). The one thing that is still said as true and isn't is a sentence in
`Sql.onModel`'s doc, which this lane's change makes the last place where the text hole is open.

## What the statements must promise (my reading, before attacking)

`Sql.keeps rule start way prog`, for every `way` and every `start` that keeps the rule, should mean:
run by `Sql.overPostgres` beside others that keep the rule, the rule holds at each gap and at the end.
For that, every thing PostgreSQL can answer one piece must be what the model answers it for *some*
`way` from *some* rule-keeping state, and where the model can't say what the database answers, the
statement must be unprovable rather than quietly about a different run. The two changes are exactly
those: a way now reaches every number (coverage), and a text with no meaning makes the goal
`Sql.NeedsMeaning`, which is empty (unprovable).

## Findings, by weight

### 1. A theorem stated on `Sql.onModel` still has the text hole, and `Sql.onModel`'s doc says it doesn't (medium; words) **[run, on PostgreSQL]**

`Sql.onModel` ignores `Unmeant`, as it must (its type has nowhere to be stuck). Its doc still says:
"what is proved here of a `prog` that is one operation or one transaction is true of a real database
too". For a transaction that fetches a `Sql.Checked` that is false. Shortest program
(`p1.sw`, `p4.sw`):

```
def careless: {Sql Shop, Fail} () :=
  let _ := bikes.fetch ()                                   -- a Sql.Checked, no meaning
  let _ := (Jobs.table.insert { id = 99, bike = "nobody's" }).save
  ()
def inOne: {Sql Shop, Fail, Throw Text} () := Sql.transaction (() => careless)

theorem inOneOnModel ∀ (shop: Shop) (way: Sql.Way) (before: shop.Clean):   -- Clean: no job 99
    (Sql.onModel shop way (() => Fail.toResult (() => Throw.toResult (() => inOne)))).fst.Clean :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before
```

It checks. Run by `Sql.overPostgres` on PostgreSQL (`p4.sh`, output `p4-output.txt`) it answered and
left job 99. Before this lane the same was true of `Sql.keeps`; now only this form is left, so the doc
should say so. The guide states rules with `Sql.keeps`, and `docs/syntax.md` says "with no gap the
proof is the one for `rule (Sql.onModel state way body).fst`", which invites the old statement.

*Fix (words only):* one sentence in `Sql.onModel`'s doc and one in `Sql.Checked.fetch`'s: a theorem
stated on `Sql.onModel` itself says nothing of a program that fetches a text with no meaning; state it
with `Sql.keeps`, which refuses. Same clause in the guide's "outside the theorems" list, where the
lane removed the text item altogether. I'd not hold the merge for anything more: closing it in the
type of `Sql.onModel` would change every test.

### 2. An author's own `Sql` handler that keeps back `Unmeant`: honest and documented **[run, on PostgreSQL]**

`p1.sw`: `hush` passes every operation on and answers `Unmeant` itself. `Sql.keeps Shop.Clean shop way
(() => hush (() => Fail.toResult (() => careless)))` is proved by `before`; on PostgreSQL the same
program left job 98 (`p4-output.txt`). `Sql.mixedWithFailures`'s doc names this kind ("handles them
itself and keeps back an `Unmeant`"), and `Sql.Mark`'s doc says a handler written outside the library
has no promise. I see no cheaper design that closes it: a flag on the statement instead of a mark
could be rewritten by the same handler. The constructor `Unmeant` being importable is what makes it
three lines; hiding it would only make the author drop every mark instead. Documented, leave.
The guide's list of what is outside the theorems doesn't mention it (it mentions records made by
hand); one clause there would do.

### 3. `Sql.Add.onModelEvery` for several adds: fine as it is; not needed as a theorem before the merge **[reasoning]**

The statement is the induction step in the right shape: for each allowed outcome there is a `key`
such that *for every `later`* the way `{ way | numbers = [key, ..later] }` gives it, and `Sql.Way.next`
of that way is `{ way | numbers = later }` by computing. So for a run whose adds PostgreSQL answered
o1, o2, …, the way with numbers `[k1, k2, …]` follows it, add by add; the witnesses don't depend on the
way. Two adds to two tables share the list and each takes its turn; a refused add and one taken back
by an inner transaction use theirs up (**[run]**, `p3.sw`: numbers `[3,4,5,6,7]` gave `3`, refused, `5`,
taken back, `7`). The model gives more than a database does (the same number twice after a
take-back), which is the safe side.

A theorem "for every program" would need a second meaning of programs in which each add is answered
by any allowed outcome, and a proof about `handle prog()` for all `prog`; the library has none of
either (that pieces come to `Sql.onModel` is tested, not proved, for the same reason). A theorem for
a list of adds folded in order is statable and would be a fair follow-up ticket. What I'd change now is
only the word: `Sql.Way`'s doc says "A theorem about every `way` is about every number a database may
make ([`Sql.Add.onModelEvery`])"; for several adds that is the step repeated, argued in
`onModelEvery`'s doc and not itself a theorem. Nothing at all is stated about `afterFailures`
(below).

### 4. The lane's other places, each

- **Order of arms in `Sql.pieces` and `Sql.attempts`: fine** **[read, run]**. `Unmeant` is `Stuck`
  wherever it arrives: first piece, after a gap, inside a transaction (the `Begin`'s `well` is then
  `Stuck`), under `orFails` (`OrEnds Stuck answer` asks `well`; `OrGoesOn Stuck rest` asks it too;
  a `failed` that is `Stuck` falls to the third arm and is asked for every `now`). Run (`p2.sw`,
  `p5.sw`): the fetch caught with `Fail.toResult` (both statements), reached only after a failure,
  behind a function value in a second transaction: each left `Sql.NeedsMeaning "select bike from jobs"`.
  `byComputing`, `byDecision`, `cases`, `()` and a looping proof don't prove `Sql.NeedsMeaning`.
- **The way advancing in all three handlers: fine** **[read]**. `Sql.onModel`, `Sql.pieces` and
  `Sql.attempts` each go to `way.next` on a saved add and on a refused one, and `World.marked` never
  restores the way. The three agree on the lane's tests.
- **After a failure the program's numbers come from `afterFailures`, the late piece keeps its own:
  fine** **[reasoning]**. The lost piece is the closure `next`, with the way as it was; the program
  goes on with `way.failed`. What matters is that the two lists are independent and both arbitrary,
  and they are: a path with i failures so far reads `afterFailures[i-1]`, and no other path of the
  same run reads that list. Every `attempt` hands its `failed` arm a world already `.failed`, for all
  four operations and `Begin`. A lost piece and the program drawing the same number is passed over by
  `find`, again the safe side. No theorem says any of this; the one test (`addAgain`) covers one add.
- **Taken because a row was put in by hand: honest and documented** **[read]**. `Sql.Add.Allows`
  and the guide say it. The library itself can't do it: the column is `generated always`, a plain
  `insert` into such a table is refused before sending, and `Sql.verify` stops on `by default`. So it
  takes another program or a hand-made write, both already "the author's word". A handler whose
  `Err` arm is reached only that way is in no proof.
- **Gaps from another connection's rolled-back transaction; an add in a transaction run again after
  a conflict: fine** **[reasoning]**. Both only change which fresh number arrives, and the body can
  carry nothing out of a run that was taken back.

### 5. What an honest author wrote before and is now refused

Each is loud, none silent **[run where marked]**:

1. A handler that fetches a `Sql.Checked` and has a `Sql.keeps` theorem, *including one that only
   reads and answers* and so did keep its rule on PostgreSQL. Refused with
   `expected Sql.NeedsMeaning …`; the reason is stated in four docs. This is the lane's purpose, and
   the SW-8142 second look asked for it, but it is a narrowing of what can be proved: if that needs
   Matt's word under D3688, it is this case.
2. A proof that split the way, `match way with | Kept => … | Reversed => …`: `E-NOT-A-CONSTRUCTOR`
   **[run, `p2.sw`]**. Intended (two ways are no longer all), but the message doesn't say to split on
   `way.reversed`, and no doc says the old form is gone. `way == Kept` still checks.
3. A proof that split on `add.run way.gap state` after `Sql.addOnModel`: the law is restated with
   `add.onModel way state`, and the two are no longer equal by computing. `examples/accept/sql-service.sw`
   needed three lines changed, so the commit's "Proofs about one add don't change" is true only of
   proofs written the guide's way.
4. An author's `Sql` handler that matches every `Sql.Mark`, or code that matches every `Sql.Pieces` or
   `Sql.Attempts`: a missing-case error. `Sql.Mark.word` is now `words`; `Sql.Attempts.went` takes the
   state; `Sql.Pieces.alone` answers an `Option`. None is mentioned outside the commit.

### 6. Small

- Guide, chapter 14: "`way` is `Kept` or `Reversed` … and which of two numbers an add makes" is the
  old meaning, followed by the new one.

## Laws and top theorems

No law or top theorem has a new condition or a weaker conclusion **[read: every `theorem`, `def`
and `type` line the three commits change in std]**. `Sql.everyMixtureKeeps`, `…Answers` and the two
`ThroughFailures` are untouched in statement; their hypothesis `each` is harder to meet (every way,
no stuck piece), which is the point. `Sql.addOnModel` and `Sql.addOnModelAllowed` are restated with
`add.onModel`, the same statements for the two old ways and now true of all. `Sql.Way.arrangePerm`
is the same. `Sql.Attempts.wentKeeps` and `Mixture.Sound` (helpers) take the state `went` now needs.
`Sql.mixed` and `Sql.mixedWithFailures` changed meaning only for a stuck request, which stays put;
under `each` there is none, so the conclusions are about the same mixtures. The three laws files
check (**[run]**: `check --std … Sql/FailuresLaws.sw Sql/KeepsLaws.sw Sql/AbilityLaws.sw`, clean),
so the `Stuck` case that `wentKeeps` doesn't write is closed by the checker, not skipped.

## What I ran

All in `/private/tmp/claude-550/s/318779087158/scratchpad/lane-8186-review`:

| File | What | Result |
|---|---|---|
| `p1.sw` | `inOneOnModel`, `hushedKeeps` | both check |
| `p4.sw`, `p4.sh`, `p4-output.txt` | the same two on PostgreSQL (nixpkgs' `postgresql`, 127.0.0.1:55611, stopped by trap) | jobs 99 and 98 saved |
| `p2.sw` | old way split; fetch caught (both statements); fetch after a failure | refused: `E-NOT-A-CONSTRUCTOR`; `Sql.NeedsMeaning` three times |
| `p5.sw` | fetch behind a function in a second transaction; five tries at proving `Sql.NeedsMeaning` | all refused |
| `p3.sw` | numbers after a refused add and a taken-back add; a number given twice | `[3,5,7]`; `[3,4,8]` (passed over, then above) |
| `stdcheck.log` | the three laws files | clean |

## Not checked

- Nothing about numbers was run on PostgreSQL (the lane's `[run]` of 3 and 4 is taken as read); a
  conflict rerun, a lost `COMMIT` and two connections' sequences are reasoning only.
- `Sql.overPostgres` beyond its one new arm; the hash snapshots; the whole std; the examples suite.
- `hand-made.sw.txt` (SW-8187) was read, not rerun.
- Whether the row-order half of a way has the hole the numbers had. I think not for one read (the
  start state is any list, so every order is some state's), and for a read after a write in one
  transaction it is the trust SW-8129's review already lists.
