# SW-8142: review of `Sql.keepsThroughFailures`

Commits 21b79602ca and ee18ed4b5f, attacked on 24 December 2026 with the compiler of batch 47 and
PostgreSQL 18.6 from nixpkgs. Programs are in [SW-8142/](SW-8142/).

**Verdict: merge after repairs.** The definitions say what their words say in every attempt but one,
and that one is real: a handler with a proof, run by `Sql.overPostgres` on PostgreSQL, saved a write
its proof says is always taken back, and gave an answer it is proved never to give (finding 1). The
hole is older than this lane (`Sql.keeps` has it), but this lane's docs say it can't happen.

## The attempts

| # | Attempt | Result |
|---|---|---|
| 1 | In a transaction: write, read, catch the read's `Fail`; commit if it failed, refuse if not | **Wrong and proved, for every rule.** Run: the write is saved (unread.sw.txt, `sly`) |
| 2 | In a transaction: catch a read's `Fail` and refuse; outside, write when the refusal comes out | **Wrong and proved.** Run: answers "smudged", which `keepsAnsweringThroughFailures` proves it never does (`twoFaced`) |
| 3 | Attempt 1 stated with `Sql.keeps` | Proved too (attempts.sw.txt): the hole is in both |
| 4 | Catch a `Fail` round a whole transaction, write after, prove with `before` | Refused, rightly (refused.sw.txt): the proof must be a pair |
| 5 | Catch a failed read outside a transaction and write | Refused, rightly (the lane's own reject example) |
| 6 | A connection lost inside a transaction, body catches it and returns, or refuses | Read in OverPostgres.sw, 453 to 520: every later operation and both marks answer `Err`, so `Sql.transaction` fails. Sound |
| 7 | A transaction inside another fails alone and the outer goes on | Can't on the host: an inner one has no failure of its own (a conflict reruns the outermost, anything else breaks all). Sound, but for attempt 1's cause |
| 8 | What a failed transaction read, carried out in the `Fail`'s text | Covered: `why` is any text, in the statement and in the law |
| 9 | A write whose answer was lost, saved again after a look | Must be proved from any `now`, twice; `Lands` plays the late arrival. Sound |
| 10 | Sent twice by the handler after a lost answer | Read `lone`, `together`, `closing`, `stopped`: a lone write and a `COMMIT` are never sent again once sent. Sound |
| 11 | `Ok (Err clash)` and going on; a handler that does nothing; one that ends in `Fail` | Played by the model as by the host. Sound |
| 12 | Two adds in one transaction, branch on their numbers | The model's numbers have a shape PostgreSQL's don't (finding 4; a test, not a proof; not run on PostgreSQL) |

## Findings

### 1. A read that fails inside a transaction without breaking it (high)

"A transaction fails once, at its beginning" is false of one failure. `Sql.Reading.fetch` (and
`Sql.Checked.fetch`) turn an answer that doesn't read into a `Fail` in the program, above the handler.
`Sql.overPostgres` is not told, so the transaction is not broken: the body can catch that `Fail`, go
on, and `COMMIT` succeeds. The model never plays it, in `Sql.pieces` or in `Sql.attempts`.

An answer doesn't read when a `bigint` column typed `Nat` holds a negative number (`Sql.verify` asks
for no check constraint), when the tables changed after the connection was checked, or under a stop in
`accepted`. The first needs only another program, or a hand, to have written one row.

```
def sly: {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() =>
  let _ := blot.save
  match Fail.toResult (() => Jobs.table.all.fetch) with
    | Ok _ => Throw.throw "nothing done"
    | Err _ => "kept the write")
```

`slyKeeps` states `Sql.keepsThroughFailures rule shop way why …` of it for every `rule`, and its proof
is `before`. With `jobs` holding the row `(1, -5)`, PostgreSQL answered "kept the write" and holds job
99 afterwards ([unread-output.txt](SW-8142/unread-output.txt)). `twoFaced` carries the failure out as a
refusal and writes outside; it answered "smudged", and `twoFacedNeverSmudges` checks.

Four sentences are false by it: "A `Fail` caught inside a `Sql.transaction` asks nothing"
(`Sql.keepsThroughFailures`); "caught inside a transaction it does no harm" (`Sql.keeps`); "whatever
its body does next" (sql-keeps-failures.sw); "a handler that catches one, goes on and breaks the rule
can't be proved" (the paper, §6).

**Smallest repair:** tell the handler. Before failing on an answer that doesn't read, `fetch` performs
one more operation of `Sql` (say `spoil why`), which `Sql.overPostgres` answers inside a transaction by
breaking it (`live.breaking`), as for a refused statement. The model never answers `Cells`, so no
statement or proof changes. The test is unread.sh expecting two failures and no job 98 or 99. Until
then the four sentences need "but for a read whose answer doesn't read".

### 2. The trust list leaves out what finding 1 rests on (medium, docs)

`Sql.mixedWithFailures` and the paper list one thing trusted beside `Sql.mixed`'s: saved whole or not
at all, at most once. Two more are trusted and should be listed there:

- That every failure inside a transaction is seen outside as one `Fail`, as if at its beginning. It
  holds by how `Sql.overPostgres` is written (a broken transaction answers `Err` to everything, its
  marks included), not by a theorem. The lane's test of it uses a stand-in that stays lost from some
  point on (`Sql.Example.lostAfter`), which is neither the host nor a database that fails one read.
- That a piece which lands late lands as if it ran whole at that moment: PostgreSQL's promise about
  serial order, stretched to a transaction whose `COMMIT` lost its answer.

I found nothing else a service can produce that a list of turns can't play: a failed piece may land at
once, later (the request having gone on, ended or stopped) or never, and a replaced connection changes
nothing, since each piece starts from any state that keeps the rule.

### 3. `orFails` on something that is neither `Last` nor `Then` (low)

It can't happen. `failed` is the program resumed with `used = True` and no transaction open; from there
a `Commit` or `TakeBack` changes neither, every other operation, a `Begin` included, goes through
`attempt` to a `Then`, and a return is a `Last`. If it did happen the third case would be wrong: it
asks `failed` to keep the rule from the stale state inside it, with no gap. Smallest repair: give
`failed` a type with only the two shapes (`Sql.Attempts.Next` is nearly it), or say in the doc why.

### 4. An add's number, on the model, is one of two (low here; older than this lane)

A theorem "for every `way`" sees two numbers: the sum of the rows' numbers, plus 1 or 2. So on the
model the second of two adds in a transaction is always twice the first, and a handler can branch on
that ([number.sw.txt](SW-8142/number.sw.txt): a test on four shops, not a proof, and not run on
PostgreSQL, which numbers it one more). `Sql.Add.Allows` (any number no row has) is the honest
statement, and neither `Sql.pieces` nor `Sql.attempts` uses it. Worth its own ticket.

## The docs

The guide's chapter 14 and `docs/syntax.md` are true but for finding 1. On saving again the guide is
right: the key makes it safe, not the look, and a booking with a made number is not safe. The proof is
of the rule, not of "charged once": the guide says so; `Sql.keepsThroughFailures`'s doc should too.

## Should it take the name `Sql.keeps`?

My view: yes in the end, after finding 1; a statement that is silent about a caught `Fail` invites the
handler nobody proved. What a user loses:

- **A statement that can be read.** `Sql.Pieces` has two shapes and `Sql.keeps` unfolds to "the rule at
  every gap and at the end". `Sql.Attempts` has four, and its meaning rests on `orFails` and on an
  argument about transactions in which this review found a hole. Keep the plain one, under another
  name, to teach from and to audit against.
- **`keepsAnswering` for free.** It becomes a pair, and `holds` must allow the failure's answer in
  every state: `match answer with | Ok shown => … | Err _ => True`. "The answer is `Ok`" can no longer
  be stated, which is right, and will surprise.
- **A parameter.** `why: Text` in every theorem, for the many handlers that catch nothing.

## Not checked

The proofs in FailuresLaws.sw beyond their statements; the paper's restated theorems; a real lost
connection or conflict on PostgreSQL (attempts 6, 7 and 10 are from reading the host); finding 4 on
PostgreSQL; a `Sql` handler of the author's own under the host; other abilities' stand-ins; replicas.
