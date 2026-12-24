# Review: `Sql.keeps` and the law about every mixture (SW-8129)

24 December 2026. Of `lane/SW-8129` at `c3ff1c1c5b`. The subject is the statements and definitions, not
the proofs: `Sql.pieces`, `Sql.Pieces.Keeps`, `Sql.keeps`, `Sql.keepsAnswering`, `Sql.mixed`,
`Sql.everyMixtureKeeps`, and what chapter 14 says of them. **[run]** means checked with batch 46's
compiler against the lane's library, the probe being in [SW-8129-keeps-review/](SW-8129-keeps-review/);
**[read]** means read in the code; **[sketch]** means my own reasoning, checked against nothing.

## Verdict

**Merge after fixes, all of them to words.** The definitions are right. I could not write a handler that
races with another request, or is stopped at a gap, and still has its `Sql.keeps`. The cut into pieces
follows what `Sql.overPostgres` sends, the gap is put where a real one is, and `everyMixtureKeeps` is
not vacuous. No restated theorem is weaker than it was.

What I could write is three wrong handlers whose `Sql.keeps` checks, each through something the model
leaves out and not through the new definitions. The guide names one of the three, in the wrong place and
too narrowly, and doesn't name the other two. Since these theorems are what "proved" will mean for a
service, the fixes below should go in before the guide states rules this way.

## Findings, by how much they mislead

### 1. A handler that catches a `Fail` outside a transaction is not looked at, and a `Fail` is not rare **[run]**

[caught-fail.sw.txt](SW-8129-keeps-review/caught-fail.sw.txt):

```
def careless (id: Nat): {Sql Shop, Fail} Text := match Fail.toResult (() => (jobById id).first.fetch) with
  | Ok _ => "looked"
  | Err _ =>
    let _ := (markDone id).save          -- done, with no charge
    "marked done, with no charge"

theorem carelessKeeps ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => careless id)) :=
  before
```

The proof is one word, and `everyMixtureKeeps` then gives the rule "for every mixture" **[run]**. On a
real database the `Err` branch runs whenever the read fails, and breaks the rule.

The lane knows this: `Sql.keeps`'s doc says it, and so does the last-but-one sentence of "What is
trusted". Two things are wrong with how it is said:

- **"The model is never down" understates it.** A lone statement also fails when it meets a conflict
  `tries` times (3 by default), with the database healthy and merely busy **[read:
  `Sql.Live.lone`]**. And a write outside a transaction fails with "nobody knows whether it was saved"
  when the connection drops under it. The natural reaction to that is to catch the `Fail` and save
  again, which is this hole exactly: the second save is in a branch no proof has seen.
- **It is not where the reader of the theorem is.** The paragraph after `everyMixtureKeepsCharged` says
  "Two things make them facts about the real service". This is a third, and it is about the reader's own
  code, not the library's.

A catch *inside* a transaction is safe: once an operation in it has failed, the rest are answered
`Broken` and the commit fails, so nothing is saved **[read: `Sql.overPostgres`, `live.broken`]**. So the
limit can be said exactly: a `Fail` from the database caught outside a transaction, by code that then
uses the database again.

*Fix:* say so beside the theorem in chapter 14, with the two everyday causes, and the advice (let a
database `Fail` end the request). *Worth a ticket:* this can be closed properly later, by letting
`Sql.pieces` answer any lone operation, or any transaction, with a failure as well. That is a design
question, and I don't think it should hold this lane.

### 2. Inside one piece the model gives one order of rows; a database needn't **[run]**

[two-orders.sw.txt](SW-8129-keeps-review/two-orders.sw.txt): a handler that, in one transaction, reads
the same unordered query twice and breaks the rule if the two answers differ. Its `Sql.keeps` checks,
because both reads are answered the same `way` round. PostgreSQL does not promise that two runs of a
query with no `order by` agree, even in one transaction (an update between them moves the row, for one).

This is older than the lane (`Sql.Way`, D4205), and the handler is contrived. But the lane's wording
makes the trust wider than it need be, and says it nowhere in the guide:

- Across a gap it is *not* trusted. After a gap the state is any `now` that keeps the rule, and that
  covers the same rows in another order, for a rule that doesn't mention order. So the assumption is
  "one order within a transaction", not "throughout a request". That is worth saying, because it is
  narrower.
- Within a transaction it is trusted, in two parts: two reads come the same way round, and a row saved
  in the transaction sits at an end of a later read, never in the middle.
- `Sql.mixed` is narrower than `Sql.keeps` here: a request arrives with one `way` and keeps it. A real
  request whose two lone reads come in different orders is no list of turns. The conclusion still holds
  for it, because `each` was proved for any state after a gap; but the sentence "every way of mixing
  requests is some list of turns" is not quite true of orders.

*Fix:* one sentence in "What is trusted", and in `Sql.Turn`'s doc.

### 3. A stand-in for another service proves the rule for that stand-in **[run]**

[one-price.sw.txt](SW-8129-keeps-review/one-price.sw.txt): a handler that asks `Parts` for a price twice
and breaks the rule if the answers differ. With the example's own `Parts.always pence`, its `Sql.keeps`
checks, under a statement that reads exactly like `billedKeeps`, whose doc says "Whatever price the
other service answers, the rule is kept".

`Sql.keeps` takes a program that performs `Sql` only, so every other ability (a clock, another service,
random bytes) is handled inside the theorem by something the author picks. The theorem is about that
handler. `Parts.always` covers every answer to one call, and nothing else: not two answers that differ,
and not a call that fails. Nothing is wrong in the library. The example is what a newcomer will copy,
and its doc says more than its statement.

*Fix:* `billedKeeps`'s doc and the guide's sentence about it say "one call, any price"; add a line that
a theorem with a stand-in is about the stand-in, and that a handler which asks twice needs one that can
answer differently each time.

### 4. Nothing asks that any database keeps the rule **[run]**

[no-such-shop.sw.txt](SW-8129-keeps-review/no-such-shop.sw.txt): with a rule no shop keeps, a request
that breaks `Charged` "keeps" it, and the theorem about every mixture checks too. Both are true and say
nothing. Every theorem here has the shape "if the shop keeps the rule before"; the pattern never
discharges that for a first shop.

A rule that is merely too strong is noticed, because some request then can't be proved. A rule that is
contradictory is the one case where everything goes through, and the user sees a row of ticks.

There is a second reading of the same gap, which matters more in practice: the service's theorem is
about a database that kept the rule *when the service started*. Rows that were there before, a
migration that fills a column, a hand-typed `update`: the guide says the last, not the first two.

*Fix:* the guide proves the rule of the empty shop (one line for `Charged`), says why, and says that the
theorem starts from a database that keeps the rule.

### 5. What is asked of PostgreSQL is a little more than the words say **[sketch]**

`Sql.mixed`'s doc and the guide lean on: serializable transactions behave "as if" run one at a time.
`Sql.mixed` needs more: that the one-at-a-time order has each request's own pieces in the order the
request did them, since a later piece is computed from an earlier one's answer. "Some serial order", as
PostgreSQL's page puts it, doesn't say that.

I believe a single PostgreSQL server gives it: a transaction that begins after another has committed
sees all of it, and the argument that every cycle has two read-write conflicts in a row, the last
committing first, goes through with "ended before the other began" added as an edge. That is my
reasoning, not a source. It would not hold for a read sent to a replica, or a `deferrable` read.

Everything else matches **[read: `Sql/OverPostgres.sw`]**: the session is checked to be serializable on
every connection, so a lone `fetch` (one statement) is a serializable transaction and is sent again at a
conflict; a lone one-step `save` likewise; a write of several steps and an add are transactions of
their own; a transaction that refuses commits its reads, so a refusal is decided on a state that
existed. A piece is atomic on both sides, so "stopped at a gap" is all the stopping there is.

*Fix:* the sentence in `Sql.mixed`'s doc and "What is trusted" names both halves: one at a time, and
each request's own in its order. A ticket to check the second half against sources.

### 6. "Pieces with nobody else about are `onModel`" is tested on three programs and said as a fact **[read]**

`Sql.keeps`'s doc: for one operation or one transaction "this is by computing the same as
`rule (Sql.onModel start way prog).fst`". True for each program one tries, and `Sql.pieces`'s clauses
are `Sql.onModel`'s with `next` put in. But there is no theorem, only the test "with nobody else about, a
program comes to what it does on the model" over three programs. It matters because tests run on
`onModel` and theorems on `pieces`: they are two models of one handler. I found no difference by
reading. *Fix:* the doc says "tested, not proved".

### 7. A handler of `Sql` of the author's own that drops a `Commit` **[read]**

Marks pass through a user's own handler of `Sql`, which can swallow one. A swallowed `Commit` leaves a
transaction open on both sides: the model then puts every later operation in one piece, and the real
connection never commits again (and `overPostgres` takes it all back at the end). The rule is not
broken, since nothing is saved. But `Sql.keepsAnswering` then speaks of a state the database never has.
`Sql.Closed`'s doc already says such a program has no promise. Enough to add "or drops one" there.

## What I tried that came to nothing

Against `Sql.pieces` and `Sql.keeps` **[read]**, with the lane's examples as the **[run]** evidence:

- **A transaction that refuses, or fails, after writing.** `TakeBack` restores the state; the next
  operation starts a new piece.
- **A `Throw` or `Fail` caught round a transaction, then more operations.** A gap, as it should be.
- **Nested transactions.** The inner `Begin` goes through `next` with one open, so no gap; an inner
  refusal takes back its own writes on both sides (a savepoint).
- **An empty transaction first, then two lone operations.** Still a gap between them.
- **Operations in a lambda given to a helper.** The cut is made by a handler as the program runs, so
  where the code is written makes no difference.
- **`State`, a clock or a call between operations.** Only computing, to `Sql.pieces`. What was read
  before a gap is stale after it, whatever held it.
- **A branch that does nothing.** One piece that leaves the state: the rule holds by `before`.
- **A `save` that clashes.** Changes nothing and counts as an operation; the next one is after a gap.
- **A transaction run again.** The body's row is closed, and the run is one piece placed later.
- **The race's handler.** Refused (`E-TYPE-MISMATCH`, run as a control), and refuted in
  `sql-keeps-race.sw`.

Against `Sql.mixed` **[read]**: a request's first piece happens at its first `GoesOn`, not when it
arrives, so it too meets whatever others left. `Stops` covers a crash, a lost connection and an uncaught
`Fail`. All three kinds of trouble the paper names are there. `everyMixtureKeeps` asks `each` for every
state that keeps the rule, not for reachable ones, which is the stronger thing to ask.

## The restated theorems, and the names

Neither service's theorem is weaker. For a handler with no gap the new statement computes to the old
one, and both proofs stand unedited (the lane's diffs; I read them and did not run them again). For a
handler with gaps the new statement gives the old one by taking `now` to be what the piece left, given
finding 6.

A newcomer can state their own `Sql.keeps` theorem: it is the old statement with the words moved. The
mixture theorem is copied, not written: the `_`, and the lambda that reorders `request way now`, are not
things one would find. That is acceptable for two lines that never change.

Names. `Sql.keeps` is good, with one reservation: it reads as "keeps the rule", and means "keeps the
rule if the others do". The doc's first sentence says so; the name can't. `Sql.pieces` and
`everyMixtureKeeps` say what they are. `Sql.mixed` is the weakest: it is the model service after some
turns, and "mixed" alone doesn't say of what. Not misleading, and not worth a rename now.

## What Matt should know when answering D4215

Stating rules with `Sql.keeps` is right, and better than what the guide had. These are its limits:

1. **It is about rules, which are facts about one state.** "Every finished job has its charge" is one.
   "A finished job stays finished", "this number only goes up", and "the row I saved a moment ago is
   still there" are not, so a handler that is right only because others never delete can't be proved,
   and no theorem says what a customer was told stays true.
2. **The others are assumed to keep the same rule, and to be this service.** Another program on the
   tables, a migration and a hand edit are outside. So is the database's state before the service first
   started.
3. **A database `Fail` caught outside a transaction leaves the proof behind** (finding 1). This is the
   one that ordinary, well-meant code can walk into.
4. **Every other ability is a stand-in the author chose** (finding 3).
5. **Three things are trusted, not proved:** PostgreSQL runs the pieces as if one at a time, each
   request's in order; each statement means on PostgreSQL what it means on the model (tested); a
   transaction sees one order of rows. And one is tested only: pieces alone are `onModel`.
6. **Nothing is said about answers** unless the author uses `keepsAnswering`, and then only about the
   answer and the state the request's own last piece left.
7. **A handler nobody states a theorem about is not looked at**, and the old statement still checks
   (the paper's question 2).

## What I ran, and what I only read

Ran, each with `scratchpad/ver-batch46/stitchwort check --std-dir` at the lane's library: the four
probes (all check), `examples/accept/sql-keeps.sw` (checks), `examples/reject/sql-keeps-no-transaction.sw`
(refused as its header says). Read: `Sql/Keeps.sw`, `Sql/KeepsLaws.sw`, `Sql/Ability.sw`, the handler of
`Sql/OverPostgres.sw`, the paper, chapter 14's changed paragraphs, both restated theorems. Not run: the
library's own check of `KeepsLaws.sw`, the guide's and the trial's services, any test, anything against a
PostgreSQL. Not read: `docs/reviews/database-newcomer-trial` beyond its two theorems.
