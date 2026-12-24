# A third newcomer writes a service with a database

24 December 2026, the batch 55 compiler, PostgreSQL 18.7. The service lends tools. It is in `SW-8294/Lending.sw.txt` (213 lines), its tests (92) and its proofs (260). I started from the guide: chapters 14 and 12 in full, parts of 13, 8 and 6. I read the second trial's report only after the work and the mistakes were done.

The service worked on the model 5 minutes after the start and on PostgreSQL 24 seconds later. Both rules were proved 19 minutes after the start. Those are an agent's minutes, on a machine with a load between 90 and 147. They compare the steps with each other and don't say how long a person needs.

## The five findings that matter most

### 1. The guide's way into a transaction fails when a query compares a date

Chapter 14 opens a transaction with two lines: `match Sql.Closed.aroundIs with | Witness closed same => rewrite same then …`. With a `Date` column in a `where`, that `rewrite` runs out of budget. This is `SW-8294/Date.sw.txt`:

```stitchwort
import Std (Bool, Date, Fail, List, Nat, Sql, Text, Throw)

@[sql]
type Loan = { id: Nat, ends: Date }
type Shed = { loans: List Loan }
def Loans.table: Sql.Table Shed Loan := Sql.table .loans (key := .id)

def endingFrom (day: Date): Sql.Query Shed Loan := Loans.table.all |> .where .ends (Sql.atLeast day)

def handler (day: Date): {Sql Shed, Fail, Throw Text} Bool := Sql.transaction (() => (endingFrom day).any.fetch)

theorem keeps ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (day: Date) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome (() => handler day)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same => rewrite same then before
```

```
[E-REWRITE-BUDGET] Error: `rewrite` couldn't decide whether a part of the goal is the rule's left side
  15 │     | Witness closed same => rewrite same then before
     │                                      ──┬─
     │                                        ╰─── comparing them by computing ran out of budget, so the rewrite can't tell which occurrences to replace
     │     Note 3: this is about cost, not truth: the two may well be equal
     │     Note 5: state the step with `calc`, or rewrite with a more specific equation
```

With `Date` replaced by `Nat` (`SW-8294/Nat.sw.txt`) it checks in a second. A date that is only written, not compared, is fine too (`SW-8294/Field.sw.txt`). The compiler's page on this error says that "no program meets this" without a lowered option.

In the real service it looked worse. There was no error, only this, for 110 seconds until my limit:

```
note: still checking `Lending.Proofs.lendingKeeps`: over 500,000,000 evaluation steps so far, unfolding `Int.add` (it stops at 10,000,000,000)
```

- **The way round** is a lemma, `inTransaction` in `Proofs.sw`, in which the transaction's body is a variable, so nothing of it is computed. With it the small program checks in a second (`SW-8294/Around.sw.txt`). Neither note led me there.
- **A relative of it** hit the handler that gives a tool back, even with that lemma: ``ran out of resources: a value was too large to write out (over 2,000,000 parts)``, with ``Note 4: it ran out while unfolding `Lending.Back.day` ``. Stating the theorem for a plain `day` instead of a `Back` cured it. I couldn't make a small program that shows this one.
- **Would have helped:** `inTransaction` in the library, and the chapter using it. I guess, without having checked, that the library's test for years after 9999 is what gets computed.

### 2. With dates, a wrong proof takes a minute or two to say so

I took `Sql.transaction` off the lending handler. The error in its proof came after 117 s. `SW-8294/GapNat.sw.txt` and `SW-8294/GapDate.sw.txt` are the same wrong handler with a `Nat` day and a `Date` day: 3 s and 48 s. The messages are the same, and the small ones are good:

```
Note 2: two things are to be shown here, and this is a proof of the first only, `One shed`; left to show is `(now: Shed) → One now → …`: write the two as a pair, `(…, ?)`, and the goal of `?` is what is left
```

The guide promises that with a theorem for each handler "a mistake is shown in seconds". That holds for numbers. In the full service the message, once it came, was about four `_`s "not worked out", because of my lemma. The hint about the transaction is what tells you the cause, and it is printed only when the check ends.

### 3. The compiler's advice for importing the generated schema leads nowhere

`Sql.Migrate` writes `def Schema.current` in the namespace you name. The guide says "which the service imports", and not how. This is `imp/`:

```stitchwort
namespace Desk.Schema          -- one file
def Schema.current: Nat := 1

namespace Desk                 -- another
test "one" := Schema.current == 1
```

```
[E-UNKNOWN-NAME] Error: unknown name `Schema.current`
   │ Note: `Schema` is the namespace `Desk.Schema`: add `import Desk (Schema)`, or write `Desk.Schema.current`
try: add `import Desk (Schema)`
```

Do that, and the same error comes back with no note at all. The other form, `import Desk.Schema (Schema.current)`, is refused with a third suggestion, `import Desk.Schema.Schema (current)`. What works is `import Desk.Schema (Schema)`, which no message says. I found it by guessing.

Everyone who puts the service in a project meets this in the first ten minutes. One line in the chapter would do, and the `try:` is wrong.

### 4. Proving from "the query found nothing" has no law, and dates have few

A service that refuses a clash asks whether there is a clashing row, and writes if there is none. So its proof starts from `(query …).any.value shed = False` and needs "then no row clashes". The library has `Sql.Query.whereSound`, which goes the other way: a row that was found passes. The guide's own rule never needs this step, and doesn't mention it.

I read the library's source for it (`Sql/Laws.sw`, `Sql/Join.sw`, `List/Membership.sw`, `Ord/Ord.sw`), and put it together from `List.memFilterIntro`, once for each `where`. Two gaps made it longer:

- `Sql.atMostHoldsNat` and `Sql.atLeastHoldsInstant` exist. For a `Date` there is neither.
- `arithmetic` doesn't read dates:

```stitchwort
theorem lateA ∀ (a b: Date) (h: (a ≤ b) = False): b < a := arithmetic
```

```
[E-ARITHMETIC] Error: `arithmetic` can't prove `Date.%compare b a = Less`
   │ unsupported structure: this goal isn't linear arithmetic on `Nat` or `Int`
```

`Ord.lessOrLe` was the answer. I found it by searching the source. *Would have helped:* a law "`any` answered no, so every row of the table fails one of the tests", and an example in the chapter of a rule kept by looking first. It is the commonest rule of this kind.

### 5. When many ask at once, some are told "something went wrong"

The rule held in every race. But when six requests at once were for one member, some of those that lost got this instead of a 409:

```
{"code":"internal","message":"something went wrong"}      [500]
500 POST /loans: the transaction was tried 3 times and met a conflict or lost the connection each time; nothing of it was saved
```

The second line is the service's log. It was 3 rounds of 20, then 3 of 40, then none of 40, all with two copies. The guide does say that running out of tries is a `Fail`, and that `tries` can be raised; I left it at 3. It doesn't say how soon that happens. The smallest program is the service itself with `python3 race.py 55941,55942 40 8`. A 503 would tell the caller to ask again; a 500 looks like a bug.

## Times

| Clock (GMT) | What |
|---|---|
| 21:47:14 | start; chapter 14 read, then 12 |
| 21:47:23 | first check in a new folder: 109 s, with nothing printed until it ended |
| 21:49:18 | first `schema`, in the project's own folder: again nothing for 105 s, and stopped by my limit. Run again, it took 8 s |
| 21:51:29 | the service checked for the first time |
| 21:52:26 | 7 tests pass on the model |
| 21:52:50 | the service listening on PostgreSQL; every route then answered as I expected, the first time |
| 21:53:06 | two copies raced |
| 21:53:33 | the proofs begin, with a look for laws in the library |
| 21:58:16 | both writes proved to keep both rules |
| 21:58:46 | the lending handler's proof runs away (finding 1) |
| 22:04:51 | the cause found: dates |
| 22:05:57 | both rules proved, for every request and every mixture of requests |
| 22:06 to 22:09 | the five mistakes |
| 22:09 to 22:11 | the race without a transaction, small programs, the second trial's points |
| 22:11:37 | everything stopped |

**Waiting and working.** About 4 of the first 5 minutes were waiting for the library to be checked, twice, since the project's folder is a new one too. That felt bad. Nothing says that it is the library, or that it happens once; the first time, I looked at the process list to see if anything was alive. After that, checks took 1 to 5 s until the proofs met dates, and those 7 minutes were mostly waiting. The whole project checks in about 25 s.

## The races

| What | Two copies of the service | Result |
|---|---|---|
| one tool, overlapping days | 100 rounds, of 4 or 8 callers | one 201 each time |
| six tools for one member | 100 rounds | three 201s each time; six rounds with a 500 among the losers |
| the same two without the transaction | 40 rounds each | the tool lent twice in 40 of 40; four out in 38 of 40 |

A query on the table after the runs with the transaction found 0 overlapping pairs, and at most 3 out. For the tools the count of 201s is the stronger evidence: the script gives each won loan back before the next round, so few were open when I looked.

## What is proved

`everyRequestKeeps` and `everyMixtureKeeps` in `Proofs.sw`. `audit` passes both, and `emptySound`, with no warnings.

- No two **open** loans of one tool share a day. No member has more than three open. No two loans have one number.
- **"Open" is my choice.** A tool given back early can be lent again for the days left, so a returned loan and a later one may overlap. The brief could be read more strictly.
- Nothing is said about answers. A service that refused everyone would keep both rules. I didn't try `Sql.keepsAnswering`.
- The day a tool was given back is not tested. It can be before the loan began.

**The program changed for the proof.** The transaction became a function of its own, `lentNow`, and the two adds got names. I split `lentNow` out before I had `inTransaction`, and didn't go back to see if it was still needed.

## The five mistakes

| Mistake | What came back, shortened | Time | Led to the cure? |
|---|---|---|---|
| The transaction forgotten | ``L-SPLIT-TRANSACTION``: "`Lending.lentNow` changes the database because of what it read there, and somebody else may change it in between … put the read and the write in one `Sql.transaction (() => …)`". The `everyOrder` test fails too: `left: [201, 201]`, `right: [201, 409]` | 4 s with `test Lending.Tests`; 117 s for the check with the proofs | yes, very well |
| A column the database doesn't have (`fullName` for `name`) | "members.fullName is not in the schema, and the schema's members.name is not among the table's columns: was fullName renamed to name?" | 27 s, as the proofs were checked again | yes |
| The same, renamed in the database itself | at the start: "stop: loans.ends is in the schema and not in the database" | at once | yes |
| One route's proof left out | "this gives 6 proofs, but the goal takes 7 … 1 proof missing", then the seven routes in order | 2 s | yes; it lists the routes and leaves you to see which is missing |
| A wrong type, `.whereIs .member "ada"` | "expected `Nat`, but this has type `Text`" | 25 s | yes. A second error, in a proof that uses the query, is noise |
| A wrong type, `(Sql.atLeast "2026-12-01")` on a date | "expected `Sql.Test Date`, but this has type `Sql.Test Text`" | 2 s | yes |
| A nullable column with a plain value, `.whereIs .returned day` | "expected `Option Date`, but this has type `Date`" | 2 s | only if you remember the chapter. It doesn't say `Some day`, or that the column may be null |

None of them misled me.

## Smaller things

- **The guide says there is no `having`.** `.groupBy (…) Sql.count |> .having (Sql.atLeast 2)` compiles (`SW-8294/Null.sw.txt`). `stitchwort doc Sql.Test` mentions it.
- **Loans of each tool in each month** can't be asked of the database, since a group has one key. The guide says so, and says to count in the handler. `toBag.entries` made that three lines, but it fetches every loan there is. A pair as the key is still refused with ``write `{ text = …, column = …, ordinal = …, worked = … }` ``.
- **`check --warnings Lending`** answers "the following required arguments were not provided: --std". It should say that a project shows its warnings anyway.
- **`doc` on one name** took 49 s for `Sql.isSound`, and `Sql.Query.any` passed my limit of 60 s. With `--theorems 0` it takes 3 s, but the theorems were what I wanted.
- **`search '?x ∈ ?xs → ?p ?x = True → …'`** is refused with a type mismatch about `Bool`. I read the source instead.
- **A rule that is a record**, as the chapter advises, can't be given to `Sql.keeps` by name. The message says what to write: `(shed => Sound shed)`. The chapter doesn't.
- **A request whose address has a number in it** can't be made with `Http.Test.postText "/loans/${loan}/return"`. The note suggests `if h: …`. The cure is `Http.Test.to`, from one sentence in chapter 8.
- **`import Lending (..)`** doesn't bring `Paths.back`. The note says so, and `import Lending (Paths, ..)` is then refused, also clearly.
- **Paths in messages** began `app/src/…` when I was inside `app`.
- **`L-SPLIT-TRANSACTION`** points at the second read only. There are two.

## What was good

- **The chapter's program can be typed over.** Tables, links, tests, `main` and the migrations worked almost as copied. Every route was right on PostgreSQL at the first try.
- **The schema tool runs before the service compiles**, though the service imports the file it is about to write.
- **`Hole.date` and `Date` in JSON** needed nothing, and their refusals are fit to show a user: `starts: expected a day such as "2026-12-24", found "1 Dec"`.
- **`Sql.everyOrder`** found the double lending in a test of four lines, with no database.
- **Goals arrive in a second or two** and can be read. `Loans.table.Keyed` cost one line for each write, as promised.
- **"`found` is already refined: use it as it is"** is the kind of note that saves ten minutes.

## The second trial's five findings

| Its finding | Did I meet it? | Now |
|---|---|---|
| 1. A forgotten transaction, and nothing says so | on purpose | **Much better.** The hint names the cause and the cure, and the chapter has a test for it. The proof is still slow to fail when there are dates: 117 s |
| 2. An exclusion constraint stops the service | I tried it afterwards | **Better in the guide, not in the message.** The stop still gives no reason and no cure. With `accepted := […]`, from the chapter, the service started and lent tools |
| 3. A count for each room and day can't be asked | yes, for tools and months | **The same, but honest.** The chapter says so and says what to do. The note for a pair is unchanged |
| 4. A loop of reads could not be proved | no: my routes read once each | **There is a law now**, `Sql.Steps`, with an example in the chapter. I didn't use it |
| 5. The rule has a hole, and failing proofs are slow | the hole, no: the chapter told me about `Keyed`. Slowness, yes | **Half better.** A missing route proof takes 2 s and says what it is. Dates bring the slowness back (findings 1 and 2) |

## What I'd have given up on, with an evening to spare

- **Not the service.** Tables to `curl` is a pleasant evening, if you get past the silent first minutes and the import.
- **The proof, at finding 1.** Everything up to there was a fair puzzle. Then the lines the guide gives stopped working, with no error, and nothing pointed at dates. I'd have kept the transaction and the `everyOrder` test, and gone to bed.

## What I didn't do

- A second migration on my own service, or a database killed under it.
- A theorem about answers, or about a database that fails.
- A search for the cause of finding 1 inside the library or the compiler.
- Any of the times twice: each is one run, on a busy machine.

## Running it

From `app/`, with a PostgreSQL that has a user `lender` and a database `lending`:

```sh
$ stitchwort run Lending.Migrate.main -- apply 127.0.0.1 5432 lender lending migrations
$ LENDING_DB_USER=lender LENDING_DB_NAME=lending stitchwort run Lending.main
```

`race.py PORT,PORT ROUNDS CALLERS` is the race. `mistake.py` makes each mistake in a copy.
