# What a program's own instance can say falsely of the database (SW-8382)

SW-8382 made `stitchwort audit` list the records of SQL text that a program
builds by hand. An instance that a program writes can also say something of
the database: how it orders a type, what it adds up. This paper goes through
the interfaces that the SQL library leans on, with the smallest false theorem
for each, and compares the ways to mend it. Nothing is built.

The programs are in [SW-8382-instances/](SW-8382-instances/). "False" means
that the theorem passes and PostgreSQL answers otherwise.

## In short

- **Seven interfaces let a false theorem through today**, and neither audit nor
  its list for `main` says a word: `Ranked`, `Worded`, `Numeric`, `Extremal`,
  `Dated`, `Stored` (with `Plain`, which makes one) and the core's `Ord`.
- **The likeliest mistake is an honest one:** a `Low`/`Medium`/`High` type held
  as text and ordered by severity. `at least Medium` finds the high alarm in
  the theorem and not in PostgreSQL.
- **`Stored` has a law, and it isn't enough.** It ties `read` to `write`, and
  leaves `kind`, `fits` and `nullable` to the author's word.
- **A mark would list them, with no new line in the guide's programs,** but it
  can't tell an honest instance from a false one.
- **Recommended:** work the order, the amount and the words out from the value
  that `Stored` writes, so that there is nothing to say falsely; give `Stored`
  the two laws it lacks; and mark what is left (`Dated`, `Ord` given by name).

## What was run, and what was only read

**Run**, with the release binary of `0efbb93b69`'s code and `STITCHWORT_JOBS=2`:

- `audit --no-search` on every program here (theorems, and what `main` trusts);
- the statements the programs send, printed by each one's `main`;
- those statements on PostgreSQL 18.6 with its values bound without a type, as
  the library sends them, on the rows of the theorems
  ([answers.sql](SW-8382-instances/answers.sql)). The database's locale was
  `C.UTF-8`. The tables were made by hand, not by the library, and the
  library's own connection was not used.

**Read, not run:** the interfaces and their uses in `std/Sql` and
`std/Postgres`; what the audit's walk does with an interface (below); all that
is said of prices, except where a program is named.

## Worst first

| Interface | What an instance promises about PostgreSQL | Law that pins it | False theorem | The model says | PostgreSQL answers | Listed |
|---|---|---|---|---|---|---|
| `Sql.Ranked` | its order of the column's values, nulls last | none | [ranked](SW-8382-instances/ranked.sw): severities held as text, `atLeast Medium` | alarm 1 (high) | no row | no |
| | | | the same, `orderBy .severity` | 2, 1 | 1, 2 | no |
| | | | [ranked-borrowed](SW-8382-instances/ranked-borrowed.sw): a depth held negated, ranked by the depth | dive 1 | dive 2 | no |
| | | | [ranked-null](SW-8382-instances/ranked-null.sw): a value held as null, ranked first | 2, 1 | 1, 2 | no |
| `Sql.Stored`, `Sql.Plain` | that `fits` is what a column can hold | `back` says nothing of it | [stored-fits](SW-8382-instances/stored-fits.sw): `fits` too small, `Sql.is` on a value that is there | seat 1 | no row, whatever is held | no |
| | that `kind` is the kind of what `write` gives | none | [stored-kind](SW-8382-instances/stored-kind.sw): text in a `bigint` column, `007` beside 7 | no row; the insert is saved | item 1; the insert is refused | no |
| | that `read` reads only what `write` would send | `back` is of written texts only | [stored-read](SW-8382-instances/stored-read.sw): 12 is read as `Large`, which is written 10 | box 1 | no row | no |
| `Sql.Numeric` | the number the database adds | none | [numeric](SW-8382-instances/numeric.sw): minutes added as seconds | 300 | 5 | no |
| `Sql.Extremal` | the value the database answers for the least and greatest | none | [extremal](SW-8382-instances/extremal.sw): the same | 180 | 3 | no |
| `Ord` (core) | in `least` and `greatest`, the database's order | its laws hold of any total order | [ord](SW-8382-instances/ord.sw): the opposite order, given by name, on a plain `Nat` column | 3 | 2 | no |
| `Sql.Worded` | the text the column holds | none | [worded](SW-8382-instances/worded.sw): words in small letters | 2, 1 | 1, 2 | no |
| `Sql.Dated` | the day in UTC | none | [dated](SW-8382-instances/dated.sw): the day an hour ahead | order 1 | no row | no |

Three of these need more than a careless instance:

- `stored-read` is false only of rows that something other than the program
  wrote. `readAsLarge` in the file shows the program reading such a row.
- `ord` works on the library's own types, since the order can be given by name
  at the call: `[ordered := opposite]`. The same syntax gives any of the others
  by name, so no `instance` line need appear.
- `ranked-borrowed` is two instances that are each reasonable alone. Only the
  pair is false.

A `fits` that is too *large* does no harm of this sort: the database refuses
the value with an error, and any operation may fail. That is read, not run.

## The interfaces that hold

| Interface | Why nothing false gets through | Tried |
|---|---|---|
| `DecEq` (`Sql.is`, `groupBy`) | `decide` answers with a proof that the values are equal or are not, so no `==` of the program's own fits. With `Stored`'s `back`, equal values are those written alike. | [refused](SW-8382-instances/refused.sw.txt): refused |
| `Sql.Columns` | `whole` says that the columns make the row again. The names are the table's own definition, taken at its word and compared at the start. | a shape in the wrong order: refused |
| `Sql.Stored`, the law `back` | what is written is read back as itself | a `write` that adds one: refused |
| `Sql.Given` | nothing pins it, and it can lie: [given](SW-8382-instances/given.sw) sends 8 for 7, and the theorem passes. But only a statement written as text takes one, and its meaning is listed already. | listed, as `seat` |
| `Sql.GroupKey`, `Sql.GroupKeyPart` | the instance gives an `Sql.Expr`, which carries its SQL with it. [group-key](SW-8382-instances/group-key.sw) says "room" and groups by day, in the text and on the model alike. A hand-made `Expr` or `GroupKeys` in one is listed. | PostgreSQL agrees |
| `Decidable` (`Sql.Shape.Whole`, `Sql.Narrows`) | carries proofs | read only |
| `Show`, `Json.Codec`, `Add` | the SQL library asks for no `Show` or codec anywhere; `Add` appears in one theorem (`Sql.Query.allowedSum`), about the program's own sum | read only |
| `std/Postgres` | declares no interface and asks for none | read only |

**A newtype with a borrowed instance** is safe when its `Stored` is
`Sql.Stored.through` with the plain projection (`.value`), and both borrow from
the same type. Any other `to` makes the borrowed order, amount or day false,
as in `ranked-borrowed`. Nothing tells the two apart today.

## Ways to mend it

### 1. The mark on the interface

Built since, on these five interfaces and for `Sql.ask` (SW-8412, SW-8411); what
follows is as it was written before.

`@[audit.byWord]` can't be written on an interface today: it is for types and
definitions. It would need that target and one more case in
`LibraryIndex::by_word`. From the code, an instance is a definition whose term
is the constructor of the interface's data type, which is what the walk looks
for.

What the walk finds was run with a stand-in, a record that is marked inside each
instance ([reach](SW-8382-instances/reach.sw)):

| The instance is | Seen |
|---|---|
| found by search | yes, named: `A.vouched` |
| made by a function of the program | yes, the function is named |
| found through another (`Option A` from `A`) | yes, both |
| given by name, or written in the statement | yes |
| made only by the library's functions | not listed, rightly |
| only a parameter (`[auto vouched: …]`) | not listed, rightly: the theorem is about all of them |

- **The library's own instances** make no noise: its definitions never count.
- **A derived instance:** the compiler derives none of these interfaces.
  `@[sql]` gives `Sql.Columns`, which wouldn't be marked.
- **Noise in `workshop`, `sql-service`, `theatre`:** none, read from their
  source, which writes no such instance. A search of
  `docs/guide`, `examples`, `docs/reviews`, `aoc`, `games` and `tools` finds
  four instances of an `Sql` interface in all: `Status.stored`, `JobId.plain`,
  `JobId.stored` and `Pounds.stored`, in `sql-mark.sw` and `sql-own-types.sw`.
- **Price for an honest program:** a line in the audit for each instance written
  as a record. For `Ranked` that is every type of the program's own that is
  compared, and the honest and the false read alike.
- **What it misses:** marked on `Stored`, `JobId.stored` isn't listed, since
  `Sql.Stored.through` makes it. That is right for `through`. But in
  `ranked-borrowed` the line would name `Depth.ranked`, which looks innocent;
  the cause is the `Stored` beside it.
- **`Ord` and `DecEq` can't take the mark.** They are the core's, and every
  program's `Ord` would be listed. `least` and `greatest` would have to be
  changed instead.

### 2. A law, or nothing left to say

Every one of these but `Dated` is a function of the value that `Stored.write`
sends: a number's place is the number, a null's is last, a text's words are the
text. So the instance need not say it.

[derived](SW-8382-instances/derived.sw) works it out:
`place`, `amount` and `words`, each a function of `Sql.Value`. Run:

- the library's own `Ranked` agrees with `place ∘ write` for `Nat`, `Int`,
  `SafeNat`, `SafeInt`, `Bool`, `Instant`, `Date` and `Option Instant`, by
  computing, or by `cases` for the option;
- `amount` agrees for `Nat` and `Option Int`, and `words` for `Text`;
- with the order worked out, the dives of `ranked-borrowed` come out as
  PostgreSQL has them, so the false theorem no longer passes.

There are two ways to use it:

- **(a) A law** in `Ranked`: `agrees: ∀ x => rank x = place (stored.write x)`.
- **(b) No instance:** `Sql.atLeast`, `orderBy`, `sum`, `least` and the rest ask
  for `Stored` alone and a condition on its kind (numbers for a sum, not text
  for an order), found by computing as `Sql.link`'s is.

`least` and `greatest` would compare by `place` too, and so stop asking for
`Ord`.

**Price for an honest program:** with (b), one line fewer than today: `JobId`
with its `Stored` can be ordered at once. A program that wants severities in
order must hold them as numbers, or order them in the program after `fetch`.
That is a program refused which is accepted today, but its theorems were false.
**Not measured:** what (b) does to the laws in `ComparisonLaws`, `OrderLaws` and
`SumLaws`, and to proofs by computing, which would pass through one more
function. That is the real cost, and it is the library's.

**`Stored` itself** then carries everything, and needs two laws more:

- `ofKind`: what is written is of the column's `kind`, or a null where
  `nullable` says so. It refuses `stored-kind`. For a type with constructors it
  is `cases`; `through` gets it from the other type.
- `fits` worked out from `kind` and `write` rather than given. It refuses
  `stored-fits` and takes a field away.

`stored-read` needs a third: what `read` accepts is written as the same value.
`through` would then ask for the way back in the other order too. That refuses
honest types which take only some values (`SafeNat` says so in `read`, and would
need the law put with care). It protects only from rows that others wrote. A
sentence in `Stored`'s doc may be enough.

**`Dated`** has no such source: its day is a function of an `Instant`. A law can
say it (`day x` is the date of the moment written), or it can go the same way:
the only values with a day are `Moment`s.

### 3. Closing the interfaces to programs

A program could then have no `Ranked` of its own.

- **What it does:** no false order can be stated. The library's instances are
  enough for its own types.
- **Price:** the program's `JobId` can't be compared or sorted at all, unless
  the library gives an instance through `Stored`, which is (b) again.
- **What it needs:** a way to seal an interface. An instance found by search
  can be refused where it is declared; a dictionary written at the call needs a
  sealed constructor. SW-8187 found that sealing a type stops proofs from
  computing through it, so this may break the proofs it protects. Not tried.
- `Stored` can't be closed: a type of one's own as a column is what it is for.

### Side by side

| | False theorems that remain | Price for an honest program | Work |
|---|---|---|---|
| 1. Mark on the six `Sql` interfaces | all, but named; `ord` unnamed | a line for each instance it writes | small |
| 2a. Laws | none of `Ranked`, `Worded`, `Numeric`, `Extremal`; `Dated` with its own | a proof, usually `byComputing`, in each instance | moderate |
| 2b. Worked out from `Stored`, with its two laws | `stored-read` | a line fewer; severities as text can't be ordered by the database | large, in the library |
| 3. Closed | `Stored`'s three | no order on its own types, or 2b | unknown |

## Recommendation

1. **2b, with the two laws of `Stored`.** It is the only one after which the
   theorem is true instead of explained. It takes something away from programs
   (an order that is not the column's), so it is Matt's decision.
2. **Until then, the mark on `Ranked`, `Worded`, `Numeric`, `Extremal` and
   `Dated`.** It is small and costs the guide's programs nothing.
3. **Not on `Stored` for now.** Its honest instances are the common ones, and a
   line for each `Status.stored` teaches readers to skip the list. If 2b is
   refused, it should be marked as well.
4. **`least` and `greatest`** should stop taking the `Ord` of the caller's
   choice, whatever else is done: this one is false on a plain `Nat` column.

If a warning is wanted before any of this, `Ranked`'s doc can say that the order
must be that of the value *as written*. It now says "a type whose order the
database and the program agree on", which the author of `ranked.sw` would think
was true.

## `Sql.ask` performed directly

`Sql.ask` sends any text and answers `Known` on the model and `Cells` on a
database. A program that performs it itself can tell which it is on:
[ask](SW-8382-instances/ask.sw) proves that it answers 42, and answers 1 on any
database. The library's comments say so (`Sql.Answer`); audit says nothing. This
theorem was run; the answer 1 is read from the program's own `match`.

Of the ability's four operations it is the only one with this hole. `write` and
`add` take an `Sql.Write` or `Sql.Add`, which are marked, and the edges of a
transaction need an `Sql.Closed`, which a program can't make.

What could list it, or stop it:

- **A mark on the operation.** `trust.rs` already lists `IO`'s operations by the
  constructor that performs one, so the walk could look for `ask`'s constructor
  in the program's definitions. It needs the attribute on an ability's
  operation, which it can't be written on now. A handler that passes a question
  on (`resume (Sql.ask statement)`) performs it too and would be listed. That is
  right, since such a handler can change the answer.
- **A definition instead of the operation.** If `ask` took a token that only
  `Sql.Reading.fetch` can make, as `mark` takes `Sql.Closed`, a program could
  ask only through an `Sql.Reading`, and building one is listed already. A
  handler would pass on the token it was given. The answer isn't sealed, so
  proofs should compute as before; not tried.
- **Marking `Sql.Answer.Known`** would list programs that build one and miss
  those that match on it, which is the case that matters.

**Price:** no guide chapter or example performs it. Five probes in
`docs/reviews` do, against the library's own `Sql` (`waiting.sw`, `clash.sw`,
`conflict.sw`, `steady.sw` and `twice.sw`), mostly to send a text that the
library has no word for. With the token each would need an `Sql.Reading` with a
meaning, and its audit would then say that the meaning is the author's.

**Recommendation:** the mark on the operation first, since nothing is refused.
The token is the better end, and refuses programs accepted today, so it is
Matt's to choose.

## Not looked at

- Interfaces that other parts of the library ask for in programs that also use
  SQL (`Http`, `Json`): they say nothing of the database.
- Databases with other locales, but for one comparison: `high` is before
  `medium` under `en-x-icu` too.
- Whether 2b keeps the hashes or the speed of the library's laws.
