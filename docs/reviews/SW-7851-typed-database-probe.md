# The typed database layer, written as a program (SW-7851)

24 December 2026. [typed-database.md](../proposals/typed-database.md)'s
design B, with the lending desk's tools and loans on it, over a pretend
database. In [typed-database-probe/](typed-database-probe/): `stitchwort
test desk.sw` (12 tests, 3 theorems); `mistakes.sw.txt`, twelve refused
programs and their messages; `changed.patch.txt`, which turns `desk.sw`
into the design as I would change it (12 tests too). What is said of
Postgres comes from the papers; none was run.

**Assumed, not decided by Matt:** a generated `Schema.sw` is the schema's
copy; B before pipe queries (C); a key is its own type outside the record.
`@[json]` stands in for the `row` mark. No type in the probe takes a row of
abilities as an argument.

**In short.** B works today and reads well: the layer is 292 lines, the
pretend database 137 (the paper's stop rule is 300), the five tasks 35 with
only the join in SQL, and a table costs its author 2 lines and a one-line
theorem. Its transactions don't work as designed: a refusal inside one is
easily saved by accident. A small library change fixes that. Two things the
paper puts off, a message naming the column and filters checked when
compiled, work now with no language change.

## Mistakes, and when each is caught

| Mistake | Caught | The useful line |
|---|---|---|
| Column misspelt in the type | checking | `["no column memebr", "column member has no field"]` |
| Wrong type in the type | checking | `["column owned is a whole number, not text"]` |
| Column left out | checking | `["column lent has no field"]` |
| Nullable, field not an `Option` | checking | `["column note may be null, and its field is not an Option"]` |
| Misspelt in a filter | checking | `["loans has no column memebr"]` |
| Wrong type in a filter | checking | `["column member holds text, and can't be compared with that"]` |
| Another table's row | checking | ``expected `Option Loan`, but this has type `Option Tool` `` |
| Another database | start | `the database's table tools is not the one this program was built for` |
| SQL without a column its row type has | the run | `the row has no column tool` |
| A null the type forbids | the run | `loans: column member is null, and its field is not an Option` |
| A value the type's rule forbids | the run | ``loans: column days: `Days` needs 1 ≤ days ∧ days ≤ 30`` |

The last three need a row to come back: on an empty table the probe says
nothing. A rule across two fields names no column: `tools: the row breaks
its type's rule: Tool needs lent ≤ owned`.

## What didn't fit

1. **`Throw Sql.Error` uses up a function's only `Throw`.** A service
   refuses with `Throw ApiError`, and `{Sql, Throw Sql.Error, Throw
   ApiError}` is `E-DUPLICATE: Throw appears twice in this row`. Each route
   must wrap its database calls, and storage code can't throw a refusal.
2. **So refusals are returned, and a returned refusal commits.** "Commit on
   return" counts `Err NoneLeft` as success. `lendCarelessly` inserts the
   loan, finds none left, returns `Err NoneLeft`, and the loan stays
   (tested). `lend` is right only because it checks before it writes.
3. **A clash can't be handled inside a transaction.** `Table.insert` reads
   the clash from the server's error (§2 B), but after an error the server
   refuses the rest (§2 A): a program that handles `Err (Taken "name")` and
   carries on loses everything at commit (tested). `on conflict do nothing`
   doesn't cover a missing reference or say which column clashed.
4. **Work dropped by another ability leaves the transaction open, and the
   next plain statement goes into it.** After a `Fail.fail` inside one,
   recovered outside, the next tool is answered `Ok` and never committed
   (tested). postgres.md §5 cleans up at the next `Begin` or on return to
   the pool; a plain statement on one connection is neither.
5. **`Table.change` can't refuse.** The paper's takes `r → r`; the desk must
   decide on the row it read. The probe's takes `r → Option r`, whose `None`
   also means "no such row", so `lend` reads twice.
6. **A clash names a constraint, not a column.** Postgres sends its name;
   the fake cheats and sends the column. `Schema.sw` must pair them.

**The change** (`changed.patch.txt`). Database functions perform `{Sql,
Fail}`: a failed database is a 500 whatever the program does, and `Sql.ask`
still gives the error as a value. `Sql.transaction` marks its statements and
catches nothing: an unmarked statement arriving while a transaction is open
means its work was dropped, by whatever ability, so the handler rolls back
first. `Table.change` takes `r → {e} r`, so the change throws its own
refusal; a table's insert has a savepoint round it, which the fake takes on
trust. `lend` becomes `{Sql, Fail, Throw Refusal}` and reads once, the
careless version saves nothing, and points 1 to 5 go. The cost: the rollback and its
locks wait for the next statement, so a request's runner must also end by
rolling back. (Catching any `Throw err` in the scope instead fails: it puts
`Throw` on transactions that throw nothing.) Nested transactions are in
neither version.

## Which language gaps bite

- Two `Throw`s in a row: the worst, and gone with the change above.
- No `row` mark: 4 `@[json.digits]` on fields that aren't JSON, and a `new
  Nat` key is refused as a field (`E-MARK-FIELD`), so `ToolId` is a record.
  The `row` mark must not inherit JSON's rule for `Nat`.
- No mark options (table, unique, references): 2 lines a table. B needn't
  wait for them.
- No field as a value: filters name columns as text, checked. Still unseen:
  a `LoanId` compared with column `tool`, both being whole numbers.

## The rule, proved

`Tool.lendKeepsRule`: if the tool decided on is the one in the table as the
write lands (`locked`), and its count was the loans out, then afterwards the
count is one more and no more than are owned. `locked` is what `for update`
must guarantee; without it two requests lend the last saw (tested). It is
about the function that decides, not `lend` run on the fake. The fake knows
no locks, so no test can notice one forgotten.

## What I'd change in the paper

- §2 B, and postgres.md §5: `{Sql, Fail}`, the marked scope, savepoints for
  clashes, a `change` that can refuse.
- §3: state the theorem as `Table.faults … = []`, a list of words, not `fits
  … = True`. The compiler prints the list, so the "one weakness" is gone and
  T3 needn't wait for checked-text.md stage 0.
- §5: the fake must refuse everything after an error in a transaction, or
  point 3 passes its tests and fails in service.
- §7: checked filters (`Table.on`, 25 lines) belong in T2. Task 2 then needs
  no SQL and runs on the fake.

## The paper's questions for Matt

1. *Where the schema's truth lives:* still his; the recommended answer
   works, with good messages.
2. *Pipe queries now or later:* "later" is stronger, since simple filters no
   longer need them. They would add joins, order, and ids told apart.

New, when this is scheduled: may database faults be `Fail`, not `Throw
Sql.Error`? Recommended: yes.
