# Chapter 14 read as a whole, and a plan for it (SW-8336)

25 Dec 2026, on batch 59 (`22d7600308`). Read beside chapters 12 and 13 and the four trials: T1 [first](database-newcomer-trial.md), T2 [second](second-database-trial.md), T3 [third](third-database-trial.md), T4 [fourth](fourth-database-trial.md). Numbers in brackets are lines of the chapter at that commit.

**Recommendation: two chapters.** 14 stays the service, from its tables to running and growing it, with the rarer facts of operation in one section near its end. The proofs become chapter 15. The facts are nearly all right and needed. What fails is the order, and paragraphs that hold five facts each.

## 1. Where a reader gets lost

| Where | Why |
|---|---|
| The schema (60-106) | A generated value is shown before the migrations it is generated from. The SQL file is only linked, 270 lines later (373), and the command that writes the schema comes at 442. |
| Order (123, 152) | Told twice, with two lists: "a number, a truth value, a moment or a day", then "a number or a moment". The first is right. Text order is spelled two ways. |
| Refused writes (249-261) | Seven clashes at once, when no handler so far tells them apart. `setExisting` is used 280 lines later. |
| Transactions (265) | The rule, a warning's code, the clock and `busy` in one paragraph. The reason for all four is in "Two requests at once" (563). |
| Routes (282, 318) | The code has `newest` and a test "from SQL text". SQL text is explained at 710. |
| A conflict (386) | Some 230 words in one paragraph: tries, a special case, why it is safe, `busy`, the log, custom words, and what `busy` doesn't cover. |
| A lost connection (388) | The exception contradicts the rule. "The operation that met it is a `Fail`", then a read "is sent again by itself". `Sql/OverPostgres.sw` has the rule: what can't have been saved is sent again, and the rest fails. |
| Migrations (384, 440-465) | `apply` and `schema` are explained twice. How a project imports the schema, which stopped T3, is half a sentence at 384. |
| A password (1020) | That `Sql.Migrate.command` can't give one is the chapter's last line. The reader needed it at `apply` (403). |
| Proofs, the order (837-905) | After the handlers come looking first, a recipe for any handler, gaps and loops. Only then does the workshop's own proof go on (907). |
| Keys in a rule (805) | Eight library names in one paragraph, about a record the reader never sees. |
| "Everything a handler can do" (889) | A recipe with names from another program (`openOf`, `Loans.table`), and no code. |

## 2. The order

**14. A service with a database**

| Heading | Teaches | From today |
|---|---|---|
| (opening) | what the workshop does, and the model in three points | 1-11 |
| Records and tables | a row, the model, a key, a link | 13-52 |
| The first migration, and the schema | the SQL, the `schema` command, the import, `faults` | 373-384, 442-450, 54-106 |
| Queries | `where`, `or`, order, `limit`, totals, rows with no match | 108-154 |
| Writes, and why one is refused | `set`, `add`, `.then`; `Taken`, `Missing`, `StillUsed`, `NoSuchRow` | 156-168, 249-263 |
| Tests with no database | `run`, `apply`, `Kept` and `Reversed` | 170-212, 322-324 |
| Handlers and routes | `fetch`, `save`, a transaction in two sentences | 214-320 |
| Running it | a server, `apply`, `main`, settings, `curl` | 328-360, 390-422 |
| The service grows | a second migration in five steps; null and unique columns; a join; groups | 426-461, 467-561, 600-708 |
| Two requests at once | why a transaction, the warning, `everyOrder`; **SW-8330, clocks, last here** | 563-598, 265 |
| SQL text | what a text may say, and what is lost | 710-751 |
| When it is in use | start checks (**SW-8309, tables that inherit, here**), collisions, lost connections, a clean stop, an old copy beside a new migration | 362-371, 386-388, 422-424, 463-465 |
| What isn't there | the limits | 1014-1020 |

**15. A rule about every request**

| Heading | Teaches | From today |
|---|---|---|
| The rule, and the plan of the proof | the statement, four steps | 753-773 |
| The writes; the handlers; the service; many at once; an empty shop | one proof from end to end, with nothing between | 775-803, 807-835, 907-955 |
| Kept by looking first | `notAny` | 837-887 |
| About a sum | **SW-8328, here** | new |
| What you may take for granted | keys, links, `check` | 805 |
| Handlers of other shapes | only reads; loops; a gap; many outcomes | 889-905 |
| About the answer | `keepsAnswering` | 957-985 |
| What is trusted | `audit`, failures, SQL text, three limits | 987-1012 |

**The choices weighed**

- *One chapter.* It would stay near 9,500 words after the cuts, with "What isn't there" hidden behind the proofs.
- *Operations in chapter 11.* That chapter is about runtimes and JavaScript, and comes before any service.
- *Operations on a page of their own.* All four trials ran on PostgreSQL within half an hour, from this chapter. Settings, `apply` and `curl` must stay in it. The rest is about 1,000 words, one section that can be lifted out whole if it grows.
- *Two chapters.* The proofs are 3,100 of the 11,500 words, need chapter 10, and are about to grow (SW-8328). All four trials ran the service first and proved afterwards.

**What the split touches**

- `guide.rs` reads every `.md` in `docs/guide`, and a quoted block names its example file and not its chapter. So the blocks move unchanged, and no test needs editing. The filter for the new file is `STITCHWORT_GUIDE_CHAPTER=15-`.
- By hand: the chapter list in `docs/guide/README.md`; chapter 14's links to its own headings (50, 104, 166, 265, 696); a line at the end of 14 that leads to 15.
- Comments that say "chapter 14" and mean the proofs: `sql-keeps.sw`, `sql-keeps-race.sw` and `sql-keeps-failures.sw` in `examples/accept`. `lint-split-transaction.sw` names the heading "Handlers".
- Keep `workshop.sw` as it is. The `audit` output quotes a line number in it (998).

## 3. What to cut or shorten

By my estimate this takes 14 from 8,300 words to about 6,700, and 15 from 3,100 to about 2,800 before SW-8328. "Trials" says who needed the fact.

| Today | Do | Where the fact lives | Trials |
|---|---|---|---|
| 48, columns by hand | cut to a clause | `doc Sql.table` | none |
| 123 and 152 | merge | "Queries" (sample B) | T2: `byCodePoint` stays |
| 212 and 324, made numbers | say once | "Tests with no database" | none |
| 247, ties and nulls | one sentence here; nulls move | "Null and unique columns"; `doc Sql.Ordered.first` | none |
| 251-261, seven clashes | table of five; `IsMade` and `NotMade` in one line | the same place; `doc Sql.Clash` | T1, T2: the list stays |
| 265, 386 and 581, why a transaction | the rule at the handler, the reason once | "Two requests at once" | T1, T2 |
| 360, defaults of the settings | table of five variables | the same place; `doc Postgres.Settings.fromEnv` | none |
| 369-371, stops and notes | the rule, two examples, `accepted` | "When it is in use"; the top of `Sql/Verify.sw` has the full list | T2: `accepted` stays |
| 384 and 442-465, the commands | say once | "The first migration"; `doc Sql.Migrate.command` | T1: arguments, `--check`; T3: the import |
| 424, a clean stop | three sentences: the symptom, the `alter role` line, migrations | "When it is in use" | none |
| 463, an old copy | the rule and one example | "When it is in use"; `Sql/Verify.sw` | T2, T4: stays |
| 496, a column of your own type | cut to a sentence | `doc Sql.Stored.through` | none |
| 548-550, no need to read first | say once for both | "Null and unique columns" | T1: 404 without a read stays |
| 581, "60 rounds of 60" | cut the count, keep the failure | T2's and T3's reports | none |
| 598, how orders are counted | keep "two or three short requests" | `doc Sql.everyOrder` | none |
| 743-749, what a text may say | keep, and correct (below) | the same place | T2: stays |
| 889, the general recipe | replace with a proof the reader can open | an example file | none |
| 987, catching a `Fail` | two sentences | "What is trusted"; `doc Sql.keepsThroughFailures` | T2 asked for less |
| 1012, rows in no order | move | "Queries" | T1 met it in a test |

**To correct**

- "Only this, and anything else is an error" (741) leaves out what `Sql/Written.sw` says it reads: `distinct on (…)`, `union all`, `nulls first` and `nulls last`, and `for update skip locked`.
- `Sql.Table.setKeyed (.id) (Sql.is id) done` (805) isn't always enough. I tried it on `set [Sql.to .done True]`: `E-TYPE-MISMATCH`. With the change named it checks (sample C).
- Chapter 13 ends by saying that a fact about every answer "isn't yet possible here". Its own section "A fact about every request" proves one.

## 4. Three samples

The code in B and C was checked with the batch 58 compiler and this branch's library, but for `addKeyed` in C.

**A. Running it** (for 386)

> **When two requests collide.** Inside a transaction you can write as if no other request were running. PostgreSQL keeps that promise by stopping a transaction when another one has changed what it read. The library then runs your body again from the start, three times in all. That is safe, because the body can only ask the database, refuse or fail.
>
> If every try collides, nothing is saved. Say what the caller should get: with `Sql.transaction (busy := Http.busy) (() => …)` it is a 503, "ask again". Without `busy` it is a 500. If your callers often want the same row, give `Sql.overPostgres` more tries: `(tries := 10)`.
>
> `busy` is only for collisions. When the database can't be reached the answer is still a 500, since asking again may not help.

**B. Queries** (for 123 and 152)

> **Order.** Rows come in no particular order until you ask for one. `.orderBy .id` puts the smallest first. It takes a number, a truth value, a moment or a day. For anything else use `.ordered`:
>
> | You want | Write |
> |---|---|
> | the newest first | `.ordered (Sql.descending .id)` |
> | by the bicycle's name | `.ordered (Sql.byCodePoint .bike).ascending` |
> | the same name, then by number | `… \|> .thenBy (Sql.ascending .id)` |
>
> Text needs `byCodePoint` because databases differ in how they sort it. This order puts capitals before small letters. After an order, `.limit 10` keeps the first ten rows. End the order with the key, or two bicycles of one name may come either way round.

**C. Proofs** (for 805)

> **What you may take for granted.** The proof knows what your rule says of the shop, and no more. If it needs another fact, put that fact in the rule. The one you will want most is that no two jobs have the same number:
>
> ```stitchwort
> type Sound (shop: Shop): Prop = { charged: shop.Charged, keyed: Jobs.table.Keyed shop }
> ```
>
> Each write then proves `keyed` in one line. After an `add` it is `Sql.Table.addKeyed done`. After a `set` it is `Sql.Table.setKeyed [changes := [Sql.to .done True]] .id (Sql.is id) done`. To use the fact, `Sql.Table.sameRow` says that two jobs with one number are one job.
>
> Hand the rule to `Sql.keeps` as `(shop => Sound shop)`. You don't need a field for a foreign key, because the library has laws for it: `deleteIntact`, `setIntact` and `changeIntact`. A `check` constraint is different: the model doesn't know it, so test it in the handler, and put it in the rule if the proof needs it.

## 5. What is missing

Each was found elsewhere, or by guessing, by the trials named.

1. **The service as a project** (T1, T2, T3). The chapter shows single files. Show the file tree, `import Workshop.Schema (Schema)`, and `stitchwort run` with a namespace.
2. **A test of an address with a number in it** (T1 to T4). `Http.Test.to Post Paths.hold (show, body)` is only in chapter 8, with `Get`. It belongs beside the first test of a service.
3. **The proof of a handler that only reads, in a transaction** (T4). The two lines with `Sql.Closed.aroundIs` still run out of budget on T4's small program `i1.sw.txt`: I ran it. `Sql.StepsWithClock.keeps` with `.bind` and `.transaction`, as in T4's report, proves it. T3's case with a `Date` now checks both ways.
4. **What a read found, as a theorem of its own** (T4). It turned minutes without a report into seconds.
5. **How many tries** (T3, T4). The chapter names `tries`, and not when three are too few. T4 had 8 failures in 720 requests with three, and none in 1,080 with ten.
6. **A whole delete** (T1): a route with the method `Delete`, `deleteExisting`, and `StillUsed` answered with a 409. The chapter has the parts and no example.
7. **The first check is slow** (T2, T3). In a new folder the library is checked once, for a minute or two. The compiler now says so; one line before the first command would do.
8. **A sum** (T4) and **clocks** (T4) are SW-8328 and SW-8330.

## Carrying it out

After SW-8328, SW-8330 and SW-8309 are merged, in three commits: the split and the new order with the words unchanged, so the diff reads as a move; the cuts and corrections; what is missing, with its examples. Then `task guide:one` for `14-` and for `15-`.
