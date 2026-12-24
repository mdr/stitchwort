# What a theorem promises when a handler uses no transaction (SW-8129)

24 December 2026. Since built, on a provisional yes to question 1 (D4215): `Sql.keeps`, in
`std/Sql/Keeps.sw`, with `Sql.keepsAnswering` for the second property, and the law about every mixture,
`Sql.everyMixtureKeeps`; the sentences of §1 are corrected. The rest is the paper as written. **[run]** means checked with batch 46's compiler and
library, in the probes of [outside-a-transaction/](outside-a-transaction/); **[read]** means read in our
code or papers; **[web]** means read in that project's own documentation (links at the end); **[sketch]**
means neither. The reasoning is mine unless a decision number is given. §5 and §6 were added after the
review ([SW-8129-keeps-review](../reviews/SW-8129-keeps-review.md)).

**In short.** A theorem about a handler is proved on a model that nobody else touches. If the handler does
two things to the database outside a transaction, somebody else can come between them, and the theorem
doesn't know. The fix I recommend is a second way to state the theorem, in which the database may change
between two such operations. Handlers with one operation or one transaction keep the proof they have, word
for word **[run]**. The newcomer's broken handler can no longer be proved **[run]**.

## 1. What is true today

The model, `Sql.onModel shop way body`, holds one state and answers every operation from it. Nothing else
changes that state. A real database gives as much in some cases only:

| The handler does | Is a theorem on the model true of a real database? |
|---|---|
| one `fetch`, or one `save` (of a write with any number of steps, or an add) | Yes. Each is one serializable transaction **[read: `Sql/OverPostgres.sw`]** |
| everything inside one `Sql.transaction` | Yes. That is D4203 |
| two or more operations, not in one transaction | **Not in general.** Another request's change can come between, and the program or the connection can stop between |

Two copies of a service on one database are enough for this. So is one copy that is stopped halfway.
PostgreSQL's promise is about "a set of Serializable transactions", each of which must "do the right thing
when run by itself" **[web 1]**. Two operations with no transaction round them are two members of that set.
The theorem is about the pair, and nothing promises the pair.

**It goes wrong in three ways.** Each example is proved on the model (the first by the newcomer), and proved
false once others may come between **[run]**:

| What goes wrong | Example |
|---|---|
| A decision rests on something no longer true | The trial's `finished`: reads a runner, sees she hasn't withdrawn, records her finish; she withdrew in between (`race-refuted.sw.txt`) |
| Half a change is seen, or is all that is ever saved | `moved`: sets one account from 100 to 60, then the other from 0 to 40; the total should stay 100 (`two-saves.sw.txt`) |
| Two reads disagree | `twice`: counts the rows twice and expects the same number (`two-saves.sw.txt`) |

**Not every handler without a transaction is wrong.** Take `Sql.transaction` off chapter 14's own
`finished`, and its rule (every finished job has its charge) still holds with others coming between, and
is proved so **[run: `workshop-loose.diff.txt`]**: `finish` marks the job and charges for it in one write,
which keeps the rule in whatever shop it meets. A good answer accepts this handler and refuses the race's.

**Which sentences promise too much** **[read]**:

- Chapter 14, "What is trusted": "that concurrent requests behave as some order of single ones is what
  serializable transactions promise". True only if each request is one operation or one transaction.
- Chapter 14, after the theorem: what makes it a fact about the real service "is that the handlers are the
  same, and that PostgreSQL does what the model says each statement does". A third thing is needed.
- `Sql/Ability.sw`, the ability's own doc: "a theorem about every allowed answer covers the handler". Each
  answer is an allowed one, but perhaps of different moments.
- `Sql.onModel`'s doc says the model meets no conflict and is never down. It doesn't say it is alone.

`Sql.transaction`'s own doc is right. So is chapter 14's `everyRequestKeepsCharged`: `finished` is one
transaction there and every other route is one operation. But nothing in the statement says so.

**What was considered before** **[read]**. [database-approaches.md](database-approaches.md) (P7) said the
assumption "should be visible in the theorem, as a premise or in the transaction's type".
[sql-ability.md](sql-ability.md) (§3) said "a handler that ran two transactions would be two bodies, and
would need its theorem for each. Not run here." Neither reached the library or the guide.

## 2. Four ways to close it

### (a) The model lets others in

A new way to say "this keeps the rule", beside `Sql.onModel`. Chapter 14's theorem would read:

```
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => Throw.toResult (() => respond request)))
```

`Sql.keeps rule start way body` says: the rule holds when `body` ends, and also each time `body` leaves the
database to others, which is between two operations not in one transaction. So a program stopped there leaves
the rule kept too. After each such point the database may be anything that keeps the rule. The others are
assumed only to keep the rule themselves; if they are this service, that is this same theorem. It is an
ordinary handler of `Sql`, 26 lines with its helper, and needs no change to the language **[run]**.

**One operation or one transaction: nothing changes.** I restated the theorem of chapter 14 and the one of
the newcomer's service (eight routes, 190 lines of proof) this way. Both proofs check with no other edit
**[run: `workshop-same.diff.txt`, `race-same.diff.txt`]**.

**The race's handler without its transaction: refused.** The natural proof stops where it should **[run:
`race-loose.diff.txt`]**:

```
[E-TYPE-MISMATCH] Error: `event.runners` here, but `now.runners` is expected
```

The runner was read from `event`, and the write meets `now`. No other proof can work: that the handler
keeps the rule is itself proved false **[run: `race-refuted.sw.txt`]**.

**The workshop's handler without its transaction: accepted**, with two changes to the proof:

```
            | Some job =>
              (before, now kept =>                                             -- the rule holds here; then, whatever `now` is
                match saved: (finish id bill.pence.toNat).apply now with
                  | Ok after => finishCharged now after id bill.pence.toNat kept saved
                  | Err clash => kept)
```

**A handler that calls another service in between** reads, calls, then reads again and writes in one
transaction **[run: `workshop-call.diff.txt`]**:

```
    | Some job =>
      let pence := Parts.priceOf job.bike                                      -- another service; no transaction is open
      Sql.transaction (() => match (jobById id).first.fetch with …)            -- reads again, decides, writes
```

Its theorem checks, for one call and any price. This is the honest program, and only this
option lets you prove something about the whole of it.

- **Still possible that shouldn't be.** A theorem stated the old way, with `Sql.onModel`, still checks:
  tests need `onModel`, so it stays. A handler nobody proves anything about is not looked at. A handler
  that catches a `Fail` outside a transaction and writes on is not covered, because the model never fails
  (true today as well; §6).
  Others that break the rule (a hand-typed `update`) are outside it, as now.
- **What gets longer.** Only proofs about handlers with several separate operations, by about a line for
  each gap.
- **Answers as well as rules.** `Sql.keeps` can take a second property, of the state and the answer, for a
  claim such as "only her own parcels are shown". It catches `twice` **[run]**.
- **Not yet proved.** That `Sql.keeps` for each request gives the rule for every mixture of requests. On
  paper it is an induction over the server's order of transactions, like `serialKeeps` in the serializable
  trial. It should be a theorem in the library.
- **Others.** Proofs about shared state elsewhere work this way. Iris, a logic for concurrent programs, lets a proof use what an invariant protects "temporarily, for one atomic step" **[web 2]**. Our
  atomic step is an operation or a transaction.

### (b) The types tell one operation from a transaction

Inside a transaction you perform one ability; outside, you may only start one:

```
def booked (booking: Booking): {Sql Shop, Fail, Throw ApiError} Response :=      -- [sketch]
  match (book booking.bike booking.owner).alone.save with …

def finished (id: Nat) (bill: Bill): {Sql Shop, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (jobById id).first.fetch with …                                          -- `fetch` works only in here
```

- **Still possible that shouldn't be.** `a.alone.fetch` followed by `b.alone.save`. A function's row says
  which abilities it may perform, not how often, so the types make the author write `alone` twice; they
  don't refuse it. To refuse it a handler would have to return its one operation as a value, with a function
  from the answer to the response, and routes would have to take that.
- **What gets longer.** Every one-operation handler, by a word, and more in the version that refuses. A
  helper that reads must be written for one side or the other.
- **A call between a read and a write.** Two `alone`s, or one and a transaction. Allowed, and as
  unprotected as today.
- **Others.** Haskell's `STM` has these types: `atomically :: STM a -> IO a` **[web 3]**. Two `atomically`s
  in a row are allowed there, with the same gap between. doobie (Scala) is alike: small database programs
  "compose … into one larger program", and `transact` runs that as a "single transaction" **[web 4]**.

### (c) A request is one transaction unless it says otherwise

This can be written today, by the author, in one line **[run: `workshop-whole.diff.txt`]**:

```
def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response := Sql.transaction (() => routed request)
```

Handlers then need no `Sql.transaction` of their own, and the theorem opens the transaction once for all
routes, not once for each handler that has one.

- **Still possible that shouldn't be.** Leaving that line out: everything checks and the old theorem holds,
  as today. If the library's server did it instead, it could not be left out, but the server would then have
  to know about databases. Matt's words on D4181 were "I think we don't want to have the framework do too
  much", so I don't propose that.
- **What gets longer.** No handler. But a request that reads once makes two round trips to the database
  where it made one (*n* + 1 for *n* statements, [the serializable trial](../reviews/serializable-rerun.md))
  **[read]**, and a conflict runs the whole request again.
- **A call between a read and a write.** Not possible inside: the compiler refuses it, "this may perform
  `Parts`, which isn't allowed here" **[run]**. Every route in the list shares the transaction, so such a
  handler has to be answered somewhere else.
- **Others.** Django has it as a setting, `ATOMIC_REQUESTS`, off unless asked for; its documentation calls
  the model's simplicity "appealing" and says "it also makes it inefficient when traffic increases". A view
  opts out with `non_atomic_requests` **[web 5]**.

### (d) A hint or an audit line

The compiler counts operations on each path through a route and reports two or more outside a transaction.

- **Still possible that shouldn't be.** Everything; it only tells you.
- **What gets longer.** Nothing, or an `@[allow]` on each honest case: the workshop's handler above, a page
  that makes two unrelated reads, the call between two operations. It can't tell the workshop's handler,
  which is right, from the race's, which is wrong. Only a proof can.
- **Others.** Leaving it to the author is common. Ecto's `transact` "runs the given function or Ecto.Multi
  inside a transaction" when you call it **[web 6]**. Slick runs actions "in auto-commit mode" without
  `transactionally` **[web 7]**. Rails wraps each `save`, and says you "should use transaction blocks
  whenever you have a number of statements that must be executed together or not at all" **[web 8]**. None
  of the three claims a theorem, so none has our problem.

### Side by side

| | (a) model | (b) types | (c) whole request | (d) hint |
|---|---|---|---|---|
| The race's broken handler | can't be proved | checks, with `alone` twice | safe if the line is there | reported |
| The workshop's harmless one | proved | checks, with `alone` twice | becomes a transaction | reported, wrongly |
| A one-operation handler | as short as today | a word longer | as short; one more round trip | as short |
| A call to another service between | provable | allowed, unprotected | refused in there | reported |
| New to learn | one statement | two kinds of operation | nothing | nothing |

## 3. Recommendation

**Do (a), and make it the way the guide and the library state a rule about a service.** The fault is in
what the theorem says, so the theorem is the place to mend it. It asks nothing of handlers or of proofs that
are already honest, and it tells a harmless gap from a harmful one, which the others can't.

Leave (b). (c) stays available to any author, in one line, and works with (a). Of (d), keep one small piece:
a line in `audit` for a theorem still stated the old way (question 2).

**The smallest first step**, all in the library and the guide:

1. `Sql.keeps` in the library, with the second property for answers, documented, and the theorem about
   every mixture of requests.
2. Chapter 14's theorem restated with it, and the four sentences of §1 corrected.
3. Two examples that must go on behaving: the race's handler, refused, and the workshop's, proved.

The sentences can be corrected at once, whatever is decided: chapter 14 should say beside the theorem that
it carries over because each handler is one operation or one transaction.

## 4. Questions for Matt

**1. Should a rule about a service be stated so that other requests can come between?**
*The problem:* today's theorem says "proved" for a handler that gives wrong answers when two copies of the
service run. *The change:* a new statement, `Sql.keeps rule shop way body`, used by the guide in place of
`((Sql.onModel …).fst).Charged`. `Sql.onModel` stays for tests. *What it should do:* make the newcomer's
handler unprovable, while proofs about one-operation and one-transaction handlers stay as they are (measured
on two services: no line of proof changed). *Recommended: yes.*

**2. Should `audit` mark a theorem that is still stated the old way?**
*The problem:* the old statement goes on checking, so somebody who copies an old example gets the old
promise and isn't told. *The change:* under a theorem whose statement runs a handler with `Sql.onModel`,
`audit` adds "about a database nobody else is using". It would also appear under old-style theorems that are
fine, and restating them removes it. *What it should do:* let a reader of the audit see which promise each
theorem makes. No warning while writing code, and nothing refused. *Recommended: yes, after 1. If 1 is no,
this line becomes the main remedy, and it should then count the operations too.*

## 5. The order the database promises

Added after the review of `Sql.keeps`. The law about every mixture needs two things of PostgreSQL: that
transactions behave as if run one at a time, and that in this order each request's own come in the order it
did them.

- **The first is promised.** "any concurrent execution of a set of Serializable transactions is guaranteed
  to produce the same effect as running them one at a time in some order" **[web 1]**.
- **The second is not, in so many words.** "Some order" is all that page says. It does say, of Repeatable
  Read, that a transaction sees "data committed before the transaction began", and that Serializable "works
  exactly the same" but for watching for conflicts **[web 1]**. So a later piece finds what an earlier one
  saved.
- **Why we believe it, on one server [sketch].** PostgreSQL's notes on its method say that a cycle of
  dependencies always has two neighbouring read-write conflicts in it, and that it breaks those. All other
  dependencies "are consistent with the commit order, because the first transaction must have committed
  before the second starts" **[web 9]**. "Ended before the other began" is a dependency of that same kind.
  Add it for every such pair, and the argument that no cycle is left reads as before; so there is an order
  that respects it too. This is my reasoning, not a published statement I found. It leans on a new
  transaction seeing everything already committed, which is not so of one sent to a replica.

## 6. Pieces that may fail (SW-8142)

**The problem.** The model never answers with a `Fail`, so `Sql.keeps` says nothing of what a handler does
after it catches one.

**The change.** A second statement, `Sql.keepsThroughFailures`, in `std/Sql/Failures.sw`. Each piece may also
fail. The program is told why, and the piece was not saved, or was saved with nobody knowing, perhaps only
after the program has gone on. The laws about mixtures are in `std/Sql/FailuresLaws.sw`, with no axioms
**[run]**.

**What it does [run: `examples/accept/sql-keeps-failures.sw`].** The review's handler, which marks a job done
after a failed read, is proved to break the rule. The same code inside a transaction is proved to keep it. So
is a handler that tells the caller to try again, and one that looks whether its write arrived before it saves
again.

**What it costs an ordinary handler: nothing in the proof.** Only the statement changes, by one more
parameter, `why: Text` **[run]**.

| Theorem | lines of proof with `Sql.keeps` | with failures |
|---|---|---|
| the workshop, every request and every mixture | as it is | no line changed but the call `(request way now why => …)` |
| the race, the same | as it is | the same |
| a handler with a gap | `now kept => …` | `now why kept => …` |
| a handler that goes on after a `Fail` | the failure isn't seen | a pair: gone well, and `now why kept => …` |

A first try asked every operation "and if it fails?". It cost 11 lines in the workshop and 22 in the race,
most of them nested pairs inside transactions. Two observations removed them all:

- **A failure that ends the program needs no question.** It leaves the state it found, which keeps the rule,
  or the state the piece would have left had it gone well, which the proof covers already. So the definition
  asks nothing there, and the law about mixtures is where that is proved to be enough. Whether the program
  ends there is found by computing, which is why no proof mentions it.
- **A transaction fails once, at its beginning.** Whatever goes wrong inside, `Sql.transaction` ends with a
  `Fail` and nothing else can be seen from outside, because its body performs only `Sql`, `Fail` and `Throw`.
  One failure at the start, for any reason, stands for all of them. This step is an argument, not a theorem. A test
  loses the database at every point of three transactions, one of which catches the failure and two of which
  have another inside: outside it is a `Fail` each time.

**Trusted beside what `Sql.mixed` trusts:**

- A failed piece was saved whole or not at all, and at most once. `Sql.overPostgres` doesn't send one again
  when it can't know whether it was saved **[read]**.
- A transaction in which anything failed is seen from outside as one `Fail`, as if at its beginning. This
  holds by how `Sql.overPostgres` is written, and is tested, not proved.
- A piece that lands late does so as if the whole of it ran at that moment. This is PostgreSQL's promise about
  a serial order, taken to cover a transaction whose `COMMIT` lost its answer.
- What is read and written means what it says. Of the library's own queries and writes that is tested against
  PostgreSQL. Of a `Sql.Meant`, and of a `Sql.Reading`, `Sql.Write` or `Sql.Add` made by hand as a record, it
  is the author's word: a write that sends an insert and says that it changes nothing is proved to keep every
  rule, and saves a row on PostgreSQL **[run: `hand-made.sw.txt`, and `spying` in
  `docs/reviews/SW-8142/second.sw.txt`]**.

**The second was false when this was built.** The review
([SW-8142-review](../reviews/SW-8142-review.md)) found it: when a row didn't read, for example a negative
number in a `Nat` column, the library's `fetch` failed and the database's handler was not told. A body could
catch that and be saved. Since SW-8181 `fetch` says so with a mark, `Spoil`, and the handler rolls the
transaction back **[run on PostgreSQL: `docs/reviews/sql-over-postgres/refused.sh`]**.

**A text with no meaning (SW-8186).** The model only fails on an SQL text with no meaning beside it, and a
database answers. So a handler that used the rows was proved to keep every rule, and broke one on PostgreSQL
**[run: `told-apart.sw.txt`, `unmeant`]**. Now nothing can be proved of a program where the model meets such a
text, with `Sql.keeps` or with failures: `fetch` says so with a mark, `Unmeant`, the program is `Stuck` there,
and what is left to prove is `Sql.NeedsMeaning text`, which has no proofs. The laws about mixtures didn't
change, since a request that keeps a rule is never stuck.

**The number an add makes (SW-8182).** The model made one of two numbers, the sum of the rows' plus 1 or 2, so
the second of two adds in a transaction was always numbered twice the first. A handler that took its writes
back in just that case was proved to keep every rule, and on PostgreSQL kept two rows, numbered 3 and 4
**[run]**. Now a `Sql.Way` holds the numbers the adds make, so a theorem for every `way` is for every number no
row has. `Sql.Add.onModelEvery` says so: for each outcome that `Sql.Add.Allows`, some way gives it, whatever
the later adds are to make. Proofs about one add didn't change; the second add of a transaction is answered
`way.next`. What failed and lands late keeps the number it was to have, and the program has others after a
failure (`afterFailures`).

**Not covered: a program that can tell the model from a database.** One is proved to keep every rule, and
breaks one on PostgreSQL **[run: `told-apart.sw.txt`, `raw`]**:

- One performs `Sql.ask` itself and looks whether it was given `Known` or `Cells`. The library's own functions
  never show a program the difference. Making `Sql.Answer` an abstract type, read only by those functions,
  would close this, and was tried (SW-8187): the function that reads an answer is then sealed like every
  function of an abstract type's home, so no proof computes through a `fetch`. `Sql.Meant.fetchOnModel`, by
  computing, was the first to fail. It needs the `@[computing]` mark of
  [computing-through-abstract.md](computing-through-abstract.md), which isn't built. Until then such a program
  is outside the theorems, and to write one an author must perform the library's own operation.

**The names (the orchestrator's provisional call).** `Sql.keeps` stays the plain statement, and
`Sql.keepsThroughFailures` stands beside it, for a program that catches a `Fail` from the database outside a
transaction and goes on. Each doc says when to use which. The stronger one could be the only one: every
theorem that uses `Sql.keeps` so far (chapter 14, the race, the examples) checks when stated with it
**[run]**, and a handler that catches a `Fail` from the database, goes on and breaks the rule would then not
be proved by oversight. The review's reasons for keeping both:

- The plain statement can be read. `Sql.Pieces` has two shapes, and `Sql.keeps` unfolds to "the rule at every
  gap and at the end". `Sql.Attempts` has four, and its meaning rests on an argument about transactions. The
  plain one is what to teach from and to audit against.
- `Sql.keepsAnswering` costs nothing more. Through failures it is a pair, and what it says must allow the
  answer given after a failure.
- `why: Text` would be in every theorem, for the many handlers that catch nothing.

## Sources

Read 24 December 2026. 1: PostgreSQL, "Transaction Isolation",
<https://www.postgresql.org/docs/current/transaction-iso.html>. 2: Iris tutorial, lecture 9, "Invariants",
<https://iris-project.org/tutorial-pdfs/lecture9-invariants.pdf>. 3: `Control.Monad.STM`,
<https://hackage-content.haskell.org/package/stm/docs/Control-Monad-STM.html>. 4: doobie, "Connecting to a
Database", <https://typelevel.org/doobie/docs/03-Connecting.html>. 5: Django, "Database transactions",
<https://docs.djangoproject.com/en/stable/topics/db/transactions/>. 6: `Ecto.Repo`,
<https://ecto.hexdocs.pm/Ecto.Repo.html>. 7: Slick, "Database I/O Actions",
<https://scala-slick.org/doc/stable/dbio.html>. 8: Rails, `ActiveRecord::Transactions`,
<https://api.rubyonrails.org/classes/ActiveRecord/Transactions/ClassMethods.html>. 9: PostgreSQL's source, `README-SSI`,
<https://github.com/postgres/postgres/blob/master/src/backend/storage/lmgr/README-SSI>.
