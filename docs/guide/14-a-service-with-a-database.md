# 14. A service with a database

The desk of [chapter 13](13-a-service-that-remembers.md) keeps what it knows in a file and rewrites the whole file on every change. This chapter's service keeps it in PostgreSQL. It is a bicycle workshop: a bicycle is booked in as a job, a finished job is charged for, and an owner can ask what they have in.

You need to know SQL, and nothing of the library, `Std.Sql`. The idea of the library is this:

- A table is described once, as a value. Queries and writes are values too, built from it with pipes.
- The database has a *model*: an ordinary record holding a list of rows for each table. Every query and write means something on the model, so tests run with no database.
- The service's handlers perform the ability `Sql`. A test handles it with the model; `main` handles it with a connection to PostgreSQL. The handlers are the same code both times.

The whole program is [examples/workshop.sw](examples/workshop.sw), and its first lines have the imports you will need:

- `POST /jobs` books a bicycle in;
- `POST /jobs/2/finish` finishes a job and charges for it;
- `GET /owners/ada/jobs` lists an owner's jobs;
- `GET /takings` is everything charged so far;
- `GET /owners/latest` lists each owner's latest job, with a query written as [SQL text](#sql-text).

Then the workshop grows, with a second migration, a join and a total for each group. That part is [examples/workshop-mechanics.sw](examples/workshop-mechanics.sw). [Chapter 15](15-a-rule-about-every-request.md) then proves a rule about every request. A service works without it.

To try the programs, work in the folder [examples](examples/). The first command there takes a minute or two, since it checks the library as well. It does so once for each folder.

## Records and tables

<!-- snippet: workshop.sw#records -->
```stitchwort
--| A bicycle left for repair. The database numbers the jobs.
@[sql]
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }

--| What a finished job cost, in pence.
@[sql]
type Charge = { job: Nat, pence: Nat }

--| Everything the workshop's database holds: the model of it.
type Shop = { jobs: List Job, charges: List Charge }
```

A row of a table is a record. `Shop` is the model: all the service's tables, each as a list of its rows. Nothing here is the library's but `@[sql]`, which makes a record's fields the columns of its table. A test writes a `Shop` as a literal.

<!-- snippet: workshop.sw#tables -->
```stitchwort
--| A charge is for a job: `charges.job` refers to `jobs.id`.
def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link .charges .job (to := .jobs) (key := .id)

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id |> .referredToBy Shop.chargeOf

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job) |> .refersBy Shop.chargeOf
```

A `Sql.Table Shop Job` says where the jobs are, in the database and in the model. Its columns are the fields of `Job`, as `@[sql]` asked: one for each field, in order, called what the field is called. A field that can't be a column (a list, say) is an error at that field. `Sql.table` takes the rest:

- where its rows are in the model, as the model's field: `.jobs`. This is the field itself (a `FieldOf Shop (List Job)`, [chapter 4](04-functions.md)), so the library knows how to read the rows and how to replace them, and calls the table `jobs` too. `(name := "job_list")` gives it another name;
- the `key`, the primary key's column.

For a record that isn't marked `@[sql]` the columns can be written by hand: `stitchwort doc Std.Sql.Shape.columns` shows how.

The pipes after it add what only some tables have. `.withMade .id` says that the database numbers this column itself (`generated always as identity`). A row of such a table is added with `table.add`, below. `.withUnique` adds a unique column ([used below](#a-column-that-may-be-null-and-a-unique-one)).

A foreign key is a `Sql.Link`. Both tables take part in it: the one that holds the column says `.refersBy`, and the one referred to says `.referredToBy`. The link is a value of its own, and names the model's fields and not the tables, because each table is defined with it. The two columns must hold the same kind of thing.

With the link on both, the model refuses what the database would: a charge for a job that isn't there, and deleting a job that has a charge. A pipe left out, or two different links, is found by the two theorems of the next section.

## The first migration, and the schema

The tables are made by numbered SQL files, the *migrations*. This service has one, [examples/workshop/migrations/0001_workshop.sql](examples/workshop/migrations/0001_workshop.sql):

<!-- snippet: workshop/migrations/0001_workshop.sql -->
```sql
create table jobs (
  id bigint generated always as identity primary key,
  bike text not null,
  owner text not null,
  done boolean not null
);

create table charges (
  job bigint primary key references jobs (id),
  pence bigint not null
);
```

Write `bigint` and `text`. With a narrower type, such as `integer` or `varchar(20)`, the service refuses to start, because the database couldn't hold every value the program can. The command `schema`, below, already says so, with the `alter table` line that widens the column, and `schema --check` fails.

A program of their own runs them, [examples/workshop-migrate.sw](examples/workshop-migrate.sw). So it still runs when the service no longer compiles against the old tables:

<!-- snippet: workshop-migrate.sw@main -->
```stitchwort
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why
```

It takes one of two commands:

- `apply` runs on the real database the files that it hasn't run yet, each in a transaction, and records each with a hash of its text. When a file fails, `apply` stops. It names the file and the statement, and shows what PostgreSQL said. Nothing of that file is kept.
- `schema` runs all the files on an empty database, which it makes and drops again, and writes what they made as a value of the program. Your own data isn't touched, but the user must be allowed to create databases.

Nothing applies migrations when the service starts. You do it, with `apply`, as [Running it](#running-it) shows.

**A server to try things on.** Both commands need a running PostgreSQL. (The tests of this chapter don't.) If you have PostgreSQL's programs and no server running, these lines make one, in a folder `pgdata`. It asks for no password and listens only on this machine:

```sh
$ initdb -D pgdata -A trust -U workshop
$ pg_ctl start -w -D pgdata -l pgdata/server.log -o "-c listen_addresses=127.0.0.1 -c port=5432 -c unix_socket_directories="
$ createdb -h 127.0.0.1 -U workshop workshop
```

`pg_ctl stop -D pgdata` stops it, and deleting the folder removes it.

**The schema.** `schema` takes the server's address and port, a user, the folder of migrations and the file to write:

```sh
$ stitchwort run workshop-migrate.sw -- schema 127.0.0.1 5432 workshop workshop/migrations Schema.sw
wrote Schema.sw: 2 tables
```

In a project you add the file's namespace as a last argument, and the service imports it: [Running it](#running-it) ends with the files and commands of such a project. With `-` in the file's place the schema is printed instead, alone on standard output.

For a build script there is `schema --check`, with the same arguments after it. It writes nothing, and fails if the schema file isn't what `schema` would write. That finds a migration added without writing the schema again, and the message names it. If no migration has changed, it shows the first line that differs: a newer library may write the file otherwise. `stitchwort fmt` changes nothing in the file. It also fails if a column has a narrower type than the program's, as the service would at its start.

Both commands sign in without a password. For a server that wants one, write the few lines round `Sql.Migrate.files` and `Sql.Migrate.apply` with your own settings.

In this chapter the schema is pasted into the one file. You don't write it or edit it:

<!-- snippet: workshop.sw#schema -->
```stitchwort
--| The database's tables as they should be, as data: written by
--| `Sql.Migrate` from the migrations (`workshop-migrate.sw`), not by hand.
def Schema.current: Sql.Schema := {
  tables = [
    {
      name = "charges",
      columns = [
        { name = "job", kind = IntegerKind, nullable = False },
        { name = "pence", kind = IntegerKind, nullable = False }
      ],
      key = ["job"],
      unique = [],
      references = [{ column = "job", target = "jobs", key = "id" }],
      checks = []
    },
    {
      name = "jobs",
      columns = [
        { name = "id", kind = IntegerKind, nullable = False, made = True },
        { name = "bike", kind = TextKind, nullable = False },
        { name = "owner", kind = TextKind, nullable = False },
        { name = "done", kind = BooleanKind, nullable = False }
      ],
      key = ["id"],
      unique = [],
      references = [],
      checks = []
    }
  ],
  migrations = [
    {
      number = 1,
      file = "0001_workshop.sql",
      hash = "874f3f16e971a680854b9a4bd2ff013512a0cf70b192cc806c75b753114f1fa8"
    }
  ]
}

--| The service's tables, for `main` to give to `Sql.overPostgres`, which
--| compares them with the schema once more when the service starts.
def Tables.all: List Sql.Described := [Jobs.table.described, Charges.table.described]

--| Each table is what the schema says, and none of the schema's is left out.
theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
```

**Do the tables fit?** `Schema.current.faults Tables.all` lists where a table's description and the schema disagree, and each table of the schema that isn't in `Tables.all`. The theorem says that the list is empty, and is worked out when the file is checked. Rename a column in the schema, or forget a table, and the theorem fails with the list as its message. For one table alone there is `Jobs.table.faults Schema.current`.

Nothing asks for the theorem itself, so write it with the first table. `Sql.overPostgres` must be given `Tables.all` too, and the service compares it with the schema again when it starts.

## Queries

<!-- snippet: workshop.sw#queries -->
```stitchwort
def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id

--| An owner's jobs, the oldest first.
def jobsOf (owner: Text): Sql.Ordered Shop Job Job := Jobs.table.all |> .whereIs .owner owner |> .orderBy .id

--| Everything charged so far, in pence.
def takings: Sql.One Shop Int := Charges.table.all.total (Sql.the .pence).sumOrZero
```

`Jobs.table.all` is every row, and each pipe narrows or orders it. `.whereIs .owner owner` is `where owner = $1`. A value is never put into the SQL text: it travels beside it.

The types say what kind of answer comes back:

- a `Sql.Query` is rows in no order;
- a `Sql.Ordered` is rows in order;
- a `Sql.One` is a single value, such as a total of everything.

`Sql.the .pence` is the column as a value, to add up or to order by. `sumOrZero` is `coalesce(sum(pence), 0)`, an `Int`. Plain `sum` would be an `Option Int`, because SQL's sum of no rows is null.

<!-- snippet: workshop.sw#more-queries -->
```stitchwort
--| The charges of less than this.
def under (pence: Nat): Sql.Query Shop Charge := Charges.table.all |> .where .pence (Sql.lessThan pence)

--| The first few jobs by the bicycle's name.
def firstByBike (count: Nat): Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .ordered (Sql.the .bike).byCodePoint.ascending |> .limit count

--| Finished jobs with no charge. There should be none.
def uncharged: Sql.Query Shop Job :=
  Jobs.table.all |> .whereIs .done True |> .whereNone Charges.table.all Shop.chargeOf.fromTarget
```

`.where .field test` is the general form. The tests are:

| Test | In SQL |
|---|---|
| `Sql.is x` | `= x` |
| `Sql.atLeast x`, `Sql.atMost x` | `>= x`, `<= x` |
| `Sql.lessThan x`, `Sql.moreThan x` | `< x`, `> x` |
| `Sql.isNull`, `Sql.notNull` | `is null`, `is not null` |
| `Sql.isIn xs` | `in (…)`: the value is one of `xs` |
| `Sql.contains part`, `Sql.startsWith part` | the text contains, or starts with, `part` |
| `Sql.containsIgnoringCase part`, `Sql.startsWithIgnoringCase part`, `Sql.isIgnoringCase x` | the same, and `=`, ignoring case |

One `.where` after another is `and`. For `or`, put each test on its field and give the whole to `.whereThat`: `.whereThat (((Sql.is "ada").on .owner).or ((Sql.is True).on .done))`.

**Searching.** The examples from here to "Order" are of the workshop's address book, in [examples/workshop-search.sw](examples/workshop-search.sw):

<!-- snippet: workshop-search.sw#search -->
```stitchwort
--| The customers whose name has `part` in it, in capitals or not.
def named (part: Text): Sql.Ordered Book Customer Customer :=
  Customers.table.all |> .where .name (Sql.containsIgnoringCase part) |> .orderBy .id
```

`named "JOSÉ"` finds `José Ñandú`. What is looked for means itself: a `%` or a `_` is only that character, and every name contains the empty text. Case is ignored in every script, one letter for one letter, so `STRASSE` doesn't find `Straße`. An accent counts: `jose` doesn't find `José`. It all means the same on every database, whatever its collation.

A search reads every row that the other tests leave. That is quick for thousands of rows. For how a name *starts* in a large table, the top of the library's `Sql/Search.sw` says how to use an index (`stitchwort std-source Sql/Search.sw` prints it).

**The children of some rows.** Don't ask once for each customer. Ask once for the phones of them all, with `Sql.isIn`, and share them out:

<!-- snippet: workshop-search.sw#children -->
```stitchwort
--| Each customer with their phones: one query for all the phones.
def withPhones (customers: List Customer): {Sql Book, Fail} List (Customer, List Phone) :=
  let phones := (Phones.table.all |> .where .customer (Sql.isIn (customers.map .id)) |> .orderBy .id).fetch
  customers.map (customer => (customer, phones.filter (.customer == customer.id)))
```

However many customers there are, their numbers are sent as one value. With none, no phone is found.

**When a test is missing**, write it: a `Sql.Test` is the SQL, given what is tested, and what it means for a value.

<!-- snippet: workshop-search.sw#by-hand -->
```stitchwort
--| The text has more than `count` characters.
def longerThan (count: Nat): Sql.Test Text := {
  pieces = subject => [Raw "char_length(${subject}) > ", Hole (Whole count.toInt), Raw "::bigint"],
  truth = text => Some (text.length > count)
}
```

It goes where the others do: `.where .name (longerThan 5)`. Put a value in a `Hole`, never in the text. That the two halves say the same is your word: no test on the model can find a slip in the SQL, so try it on a database. For a column that may be null, `truth` gives `None` for a null. If the other tests leave few rows, it may be simpler to fetch them and use `.filter`.

**Order.** Rows come in no particular order until you ask for one. `.orderBy .id` puts the smallest first. It takes a number, a truth value, a moment or a day. For anything else use `.ordered`:

| You want | Write |
|---|---|
| the newest first | `.ordered (Sql.descending .id)` |
| by the bicycle's name | `.ordered (Sql.byCodePoint .bike).ascending`, or `(Sql.the .bike).byCodePoint.ascending` |
| the same name, then by number | `… \|> .thenBy (Sql.ascending .id)` |

Text needs `byCodePoint` because databases differ in how they sort it. This order puts capitals before small letters. It also compares, in a `.whereThat`: `(Sql.byCodePoint .owner).atLeast "m"`.

After an order, `.limit 10` keeps the first ten rows. End the order with the key, or two bicycles of one name may come either way round. For the ten after those, see [A page at a time](#a-page-at-a-time).

**Rows with no match.** `.whereNone others link` keeps the rows that no row of `others` goes with: it is `where not exists`. `.whereAny others link` keeps the rows that some row of `others` goes with, each once: `where exists`. `others` is a query too, so it can have a `.where` of its own.

Which rows go together is the link's to say. `Shop.chargeOf.fromTarget` goes from a job to its charges, and `Shop.chargeOf.toTarget` from a charge to its job.

## A page at a time

A list that grows needs pages, and usually filters that a request may leave out. This is `GET /jobs?owner=ada&since=2026-12-01`, in [examples/workshop-pages.sw](examples/workshop-pages.sw), where a job also has the moment it was `booked` in:

<!-- snippet: workshop-pages.sw#query -->
```stitchwort
--| What a request may ask for. Each part may be left out.
type Ask = { owner: Option Text, since: Option Date, after: Option Text }

def Paths.jobs: Path Ask :=
  Path.of (owner since after => { owner, since, after })
    |> .at "jobs"
    |> .query .owner (Hole.text "owner")
    |> .query .since (Hole.date "since")
    |> .query .after (Hole.text "after")
    |> .path

--| The jobs asked for, the newest first.
def Ask.jobs (ask: Ask): Sql.Ordered Shop Job Job :=
  Jobs.table.all
    |> .whereGiven .owner Sql.is ask.owner
    |> .whereGiven .booked Sql.atLeast (ask.since.map (day => Instant.at day 0 0 0))
    |> .ordered (Sql.descending .booked)
    |> .thenBy (Sql.descending .id)
```

`.whereGiven .owner Sql.is ask.owner` is `.where .owner (Sql.is owner)` when the request names an owner, and nothing when it doesn't. For a condition that isn't one field's there is `.whereThatGiven`, which takes a function that makes the condition.

A page starts after the last row of the page before it. That row's place is a *cursor*, a text, and it goes in the link to the next page:

<!-- snippet: workshop-pages.sw#handler -->
```stitchwort
@[json]
type Page = { bikes: List Text, next: Option Text }

def pageSize: Nat := 20

def listed (ask: Ask): {Sql Shop, Fail, Throw ApiError} Response :=
  let jobs := ask.jobs
  let Some rest := jobs.afterGiven ask.after
    else Http.refuse Status.badRequest "bad_after" "after: not a place in this list"
  let found := (rest.limit (pageSize + 1)).fetch
  let page := found.take pageSize
  let next := match page.last with
    | Some last if found.length > pageSize => Some (Paths.jobs.link { ask | after = Some (jobs.cursor last) })
    | _ => None
  Http.ok ({ bikes = page.map .bike, next }: Page)
```

- `jobs.cursor last` is the place of a row in this order.
- `jobs.after cursor` is the rows that come after it, in the same order. It answers `None` for a text that isn't one of this order's cursors, which is the caller's mistake, so a 400. `.afterGiven` takes the `Option` as the request has it: with no cursor, every row.
- One row more than the page is asked for. If it comes, there is a next page.

The order is written once, in `Ask.jobs`, and both the cursor and the condition are made from it. It may have several columns, some up and some down, and columns that may be null. The SQL here is `where ("booked", "id") < ($1, $2)`, and an index on `(booked, id)` takes the database straight to the place, however far down the list it is. For columns that go different ways, or may be null, the condition is longer, and an index on the first column helps less.

End the order with the key. A page that ends between two rows level in the order would lose the second.

<!-- snippet: workshop-pages.sw#tests -->
```stitchwort
--| Fifty jobs, two booked in at each moment.
def shop: Shop := {
  jobs = (1 ..= 50).map (id =>
    { id, bike = "bike ${id}", owner = "ada", booked = Instant.at (Date.of 2026 12 1) (id / 2 % 24) 0 0 })
}

def everything: Ask := { owner = None, since = None, after = None }

test "the pages one after another are the whole list" :=
  let pages := everything.jobs.pages shop pageSize 50
  pages.map .length == [20, 20, 10] ∧ pages.concat == everything.jobs.run shop

--| Why the workshop refuses a request, if it does.
def refused (ask: Ask): {Fail} Option Text :=
  match (Sql.onModel shop Kept (() => Throw.toResult (() => listed ask))).snd with
    | Ok _ => None
    | Err refusal => Some refusal.code

test "a cursor of another order, or one written by hand, is refused" :=
  let other := Jobs.table.all.orderBy .id |> .cursor { id = 7, bike = "", owner = "", booked = Instant.ofMicros 0 }
  refused { everything | after = Some other } == Some "bad_after"
    ∧ refused { everything | after = Some "7" } == Some "bad_after"
    ∧ refused everything == None
```

`jobs.pages shop 20 50` is what someone gets who follows the links, for a test: pages of 20, and at most 50 of them. That they make up the whole list, each row once, is a theorem of the library, `Sql.Table.pagesAreAll`, for a list whose order ends in the table's key. [examples/accept/sql-pages.sw](../../examples/accept/sql-pages.sw) says it in one line of a list with every filter. It is about a list that doesn't change. If a job is booked in while someone reads, no row they see comes twice, and none that was there is passed over.

A cursor isn't secret: its holder can read the values in it, and can write another. It only says where to start, so it lets nobody see a row that the filters leave out. Keep the filters in the link, as `{ ask | after = … }` does.

## Writes, and why one is refused

<!-- snippet: workshop.sw#writes -->
```stitchwort
--| Takes a bicycle in. The database gives the job its number.
def book (bike owner: Text): Sql.Add Shop := Jobs.table.add (id => { id, bike, owner, done = False })

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to .done True] .id (Sql.is id) |> .then (Charges.table.insert { job = id, pence })
```

A `Sql.Write` is one or more statements saved together or not at all: `.then` joins two. `set` is an `update`. The list says which columns get which values, and the field and test after it say which rows, as they do for `where`. `table.delete .id (Sql.is id)` is written the same way. `setThat` and `deleteThat` take a whole condition instead, as `.whereThat` does. `table.change row` puts a whole row in the place of the one with its key.

A `set`, `change` or `delete` that matches no row is saved all the same, having changed nothing, as in SQL. When there must be a row, write `setExisting`, `changeExisting` or `deleteExisting`, which are refused if there is none ([used below](#a-column-that-may-be-null-and-a-unique-one)).

`table.insertOrChange row` adds the row, or puts it in the place of the one with its key: what a program writes that keeps a table in step with somebody else's list. It is one statement, so other tables may refer to the row all the while. Taking the row away and putting it back would be refused then. It doesn't say which of the two it did, and it isn't for a table whose key the database makes. [examples/accept/sql-insert-or-change.sw](../../examples/accept/sql-insert-or-change.sw) is a whole sync, with a proof that a row saved a second time changes nothing.

`book` is a `Sql.Add`, not a `Sql.Write`, because it answers something: the number the database gave the new job. `add` takes the row as a function of that number.

**When a write is refused.** `write.save` answers `Ok`, or `Err` with a `Sql.Clash`. It is a value because the service should decide what to tell the caller:

| Clash | Why | Answered to |
|---|---|---|
| `Taken table` | a row there has that key, or that value in a unique column | an insert, an add, a `set`, a `change`; an `insertOrChange` only for another unique column |
| `Missing table column target` | the column refers to a row of `target` that isn't there | an insert, an add, a `set`, a `change` |
| `CantHold table column why` | the database can't hold the value, and `why` says what is wrong with it, such as `OutsideBigint` | an insert, an add, a `set`, a `change` |
| `StillUsed table by column` | the table `by` still refers to the row | a delete, or a change of the column referred to |
| `CheckFails table check` | the row would break a rule of the table's ([below](#a-rule-about-one-row)) | an insert, an add, a `set`, a `change` |
| `NoSuchRow table` | no row matched | `setExisting`, `deleteExisting`, `changeExisting` |

An `insertOrChange` is refused with `Missing`, `CantHold` and `CheckFails` as an insert is. Two more are mistakes in the program: `IsMade` (the write gives a number that the database makes, so use `add`) and `NotMade` (the table has no `.withMade`, so use `insert`).

Import the ones you match on: `import Std.Sql.Clash (Taken)`.

Written into a log, `"${clash}"`, a `CantHold` gives its reason in words, and never the value, which may be private: ``CantHold "orders" "pence": a number outside `bigint`, which goes from -2^63 to 2^63 - 1``. A `match` that doesn't care about the reason is `CantHold _ _ _`. The reasons are the constructors of `Sql.Unheld`.

**What isn't a clash.** The model knows a `check` constraint only if the table declares it. A write that breaks another one saves nothing, and the caller gets a 500; the log names the constraint. An insert is `Taken` only when a row shares a key that the table declares. One that PostgreSQL refuses by any other rule is a 500 too, and the log names the table's constraints.

Anything else that goes wrong with a database is a `Fail`. Let it end the request: the server answers 500, and the caller may ask again.

## Tests with no database

Each of these values can be asked what it means on a `Shop`, and what it sends:

<!-- snippet: workshop.sw#model-tests -->
```stitchwort
def shop: Shop := {
  jobs = [
    { id = 1, bike = "red tourer", owner = "ada", done = True },
    { id = 2, bike = "tandem", owner = "ada", done = False },
    { id = 3, bike = "blue folder", owner = "bob", done = False }
  ],
  charges = [{ job = 1, pence = 2500 }]
}

test "an owner's jobs, oldest first" := (jobsOf "ada").run shop |> .map .bike == ["red tourer", "tandem"]

test "what the query sends" :=
  (jobsOf "ada").statement.text
    == "select \"id\", \"bike\", \"owner\", \"done\" from \"jobs\" where \"owner\" = $1 order by \"id\""

test "charges under an amount, and the first two bicycles by name" :=
  (under 2500).run shop == [] ∧ (firstByBike 2).run shop |> .map .bike == ["blue folder", "red tourer"]

test "a finished job whose charge is lost is found" :=
  uncharged.run shop == [] ∧ uncharged.run { shop | charges = [] } |> .map .id == [1]

test "finishing a job marks it and charges for it" :=
  ((finish (id := 2) (pence := 4000)).apply shop).map (after =>
    (after.jobs.filter .done |> .map .id, after.charges.map .pence))
    == Ok ([1, 2], [4000, 2500])

test "finishing it twice is refused: a job has one charge" :=
  (finish (id := 1) (pence := 100)).apply shop == Err (Sql.Clash.Taken "charges")

test "a booked job gets a number no job has, whichever the database picks" :=
  ((book "trike" "cy").run 0 shop).map .fst != ((book "trike" "cy").run 1 shop).map .fst
    ∧ ((book "trike" "cy").run 0 shop).map .snd.jobs.length == Ok 4
```

Run them with `stitchwort test workshop.sw`. `query.run shop` is the rows, `write.apply shop` is the shop afterwards or the `Sql.Clash` that refused it, and `.statement.text` is the SQL. The model keeps the constraints the tables declare: finishing a job twice is `Taken "charges"`, since a job has one charge.

The last test is about a number nobody chooses. PostgreSQL promises only that a made number is new; it leaves gaps. So `add.run gap shop` is one outcome a database may give, and a different `gap` gives a different number. The test runs it with two gaps, and checks only what no database can change.

## Handlers and routes

<!-- snippet: workshop.sw#handlers -->
```stitchwort
@[json]
type Booking = { bike: Text, owner: Text }

@[json]
type Bill = { pence: SafeNat }

--| One statement: the database's answer is the job's number.
def booked (booking: Booking): {Sql Shop, Fail, Throw ApiError} Response :=
  match (book booking.bike booking.owner).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err _ => Http.refuse Status.conflict "not_booked" "the job could not be booked"

--| Reads, decides and writes, as one transaction.
def finished (id: Nat) (bill: Bill): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (jobById id).first.fetch with
      | None => Http.refuse Status.notFound "no_such_job" "no job has that number"
      | Some job =>
        match (finish id bill.pence.toNat).save with
          | Ok _ => Http.ok job.bike
          | Err _ => Http.refuse Status.conflict "already_finished" "that job was finished before")

def listed (owner: Text): {Sql Shop, Fail} Response := Http.ok ((jobsOf owner).fetch.map .bike)

def taken: {Sql Shop, Fail} Response := Http.ok "${takings.fetch}"
```

The handlers perform `Sql Shop`: `query.fetch` asks, and `write.save` and `add.save` write. They don't say which database. Their rows have no `Net` and no `IO`, so a handler can't do anything but ask the database, refuse and fail.

`.first.fetch` is one row or `None`. After an order it is the first in that order. `.any.fetch` is a `Bool`: whether there is a row.

**A transaction.** `finished` reads, decides and writes. Another request's write must not come between, so `Sql.transaction` makes the three one. Do the same in every handler that reads and then writes: [Two requests at once](#two-requests-at-once) shows what goes wrong without it.

The body of a transaction can ask the database, refuse and fail, and nothing else. So read the clock before it, and see [Something that runs out](#something-that-runs-out) before you compare that time with one in the database.

`(busy := Http.busy)` is what the caller gets when other requests were in the way at every try: a 503 that says to ask again ([When it is in use](#when-it-is-in-use) says more).

A program with nobody to refuse, a worker say, leaves `busy` out and the refusal's type open: `def claim (id: Nat): {Sql Shop, Fail, Throw r} Option Job := Sql.transaction (() => …)`. A handler can call that too. At the top of the worker `Fail.toResult (() => Throw.never (() => work ()))` is the answer or why it failed: `Throw.never` takes away a `Throw` that nothing throws.

The job's number is answered with `[codec := Json.digits]`: a JSON number with every digit written. A `Nat` has no JSON codec unless one is named, because a program that reads JSON numbers as floats rounds a whole number past 2^53 without saying so. `SafeNat`, as in `Bill`, is the type that stays below that. A database's `bigint` can hold more.

<!-- snippet: workshop.sw#routes -->
```stitchwort
def Paths.job: Path Nat := Path.from "jobs" |> .hole (Hole.nat "id")

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "jobs" |> .body Booking) booked,
      Route.on Post (Paths.job |> .at "finish" |> .body Bill) ((id, bill) => finished id bill),
      Route.on Get (Path.from "owners" |> .hole (Hole.text "owner") |> .at "jobs") listed,
      Route.fixed Get (Path.from "takings") (() => taken),
      Route.fixed Get (Path.from "owners" |> .at "latest") (() => newest)
    ]
    request
```

These are the routes of chapters [8](08-abilities.md#routes) and [12](12-write-a-service.md). (`newest` is the query in [SQL text](#sql-text).) Each handler that writes, however small, has a name and a type of its own, which [a proof about it](15-a-rule-about-every-request.md#the-handlers) will need. The one thing to notice is `respond`'s row: `Sql Shop` is still in it. Something outside must handle it, and a test does so with the model:

<!-- snippet: workshop.sw#served -->
```stitchwort
--| The answers to `requests` in turn, and the shop afterwards.
def served (way: Sql.Way) (requests: List Request): (Shop, List (Nat, Text)) := Sql.onModel shop way (() =>
  requests.map (request =>
    let response := Http.answer respond request
    (response.status.code, response.body.toText.getOr "")))

def finish2: Request := Http.Test.post "/jobs/2/finish" ({ pence = 4000 }: Bill)

test "finished once, then a 409, and a 404 for no job" :=
  let (after, answers) := served Kept [finish2, finish2, Http.Test.post "/jobs/9/finish" ({ pence = 1 }: Bill)]
  answers
    == [
      (200, "\"tandem\""),
      (409, "{\"code\":\"already_finished\",\"message\":\"that job was finished before\"}"),
      (404, "{\"code\":\"no_such_job\",\"message\":\"no job has that number\"}")
    ]
    ∧ after.charges.map .job == [2, 1]

test "the takings after a job is finished, whichever way the database answers" :=
  (served Kept [finish2, Http.Test.get "/takings"]).snd.map .snd == ["\"tandem\"", "\"6500\""]
    ∧ (served Reversed [finish2, Http.Test.get "/takings"]).snd.map .snd == ["\"tandem\"", "\"6500\""]

test "a booking answers the job's number, which a test must not name" :=
  let book := Http.Test.post "/jobs" ({ bike = "trike", owner = "cy" }: Booking)
  (served Kept [book, Http.Test.get "/owners/cy/jobs"]).snd.map .fst == [201, 200]
    ∧ (served Kept [book, Http.Test.get "/owners/cy/jobs"]).snd.drop 1 == [(200, "[\"trike\"]")]

test "each owner's latest job, from SQL text: the model answers with the meaning beside it" :=
  (served Reversed [Http.Test.get "/owners/latest"]).snd == [(200, "[\"ada: tandem\",\"bob: blue folder\"]")]
```

`Sql.onModel shop way body` runs `body` with every query and write answered from `shop`, and gives back the shop afterwards with the body's result. So `served` is the whole service, routing and JSON and transactions included, with no database and no network.

A database may answer in more than one way, and `way` says which the model takes: the order of the rows of a query with no `order by`, and the numbers the adds make. `Kept` and `Reversed` are two ways, each with an order and numbers of its own. A test that passes only one way leans on luck, so run the tests that read rows both ways, as the takings test does. To choose the numbers, write the way as a record: with `{ reversed = False, numbers = [9, 7] }` the first add makes 9 and the second 7. (A number that a row has already is passed over, as no database would make it.) `orders` does it for the rows, a list of places for each read: `{ Kept | orders = [[1]] }` puts the first read's second row first, which neither `Kept` nor `Reversed` does of three.

**A number in the address.** `Http.Test.post` takes its address as written in the test. It doesn't take one with a value in it, `"/jobs/${id}/finish"`, because nothing shows when the file is checked that this is an address. For that there is `Http.Test.to`. It takes the route's path and what its holes hold, in the order in which the handler gets them:

<!-- snippet: workshop.sw#addressed -->
```stitchwort
--| The request to finish the job of this number.
def finishing (id: Nat): {Fail} Request :=
  Http.Test.to Post (Paths.job |> .at "finish" |> .body Bill) (id, { pence = 4000 })

test "each unfinished job can be finished" := (served Kept ([1, 2, 3].map finishing)).snd.map .fst == [409, 200, 200]
```

It performs `Fail`, since a text put in a path might make no address. A test may do that, and a helper like `finishing` says so in its type.

## Running it

This needs a PostgreSQL with a database `workshop` and a user `workshop`, such as [the one made above](#the-first-migration-and-the-schema).

First make the tables, in the folder [examples](examples/). `apply` takes the server's address and port, the user, the database and the folder of migrations:

```sh
$ stitchwort run workshop-migrate.sw -- apply 127.0.0.1 5432 workshop workshop workshop/migrations
0001_workshop.sql: run and recorded, in one transaction
```

The service itself reads its settings and connects:

<!-- snippet: workshop.sw#settings -->
```stitchwort
type Settings = { database: Postgres.Settings, port: Nat }

--| The database from `WORKSHOP_DB_HOST`, `_PORT`, `_USER`, `_NAME` and
--| `_PASSWORD`, and the port to listen on from `WORKSHOP_PORT`.
def Settings.read (): {Env, Fail} Settings :=
  let written := Env.getOr "WORKSHOP_PORT" "8080"
  {
    database = Postgres.Settings.fromEnv "WORKSHOP_DB",
    port = (written.toNat.filter (n => n ≤ 65535)).orFail
      "WORKSHOP_PORT: expected a number up to 65535, got '${written}'"
  }
```

<!-- snippet: workshop.sw#main -->
```stitchwort
--| What the check of the database noted on connecting: before the first
--| request is taken, and whatever is new when it connects again.
def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          if uncharged.any.fetch then Fail.fail "a finished job has no charge: put that right first"
          Http.serveWith (port := settings.port) (request => respond request))))))
```

`Sql.overPostgres settings schema (tables := …) body` handles `Sql` with a connection. It needs the real network, the clock and randomness (for the sign-in), so it stands outside the server. That is why the server is `Http.serveWith`, which takes a function from a request. `Http.serve` takes a list of routes, and can't be used when the handlers perform an ability handled round the server.

The `if` before it asks `uncharged` once, and doesn't start the service on a shop where a finished job has no charge. [Chapter 15](15-a-rule-about-every-request.md#the-rows-that-are-there) says what the question is for.

**Settings.** `Postgres.Settings.fromEnv "WORKSHOP_DB"` reads five variables:

| Variable | Holds | If it isn't set |
|---|---|---|
| `WORKSHOP_DB_HOST` | the server's address | 127.0.0.1 |
| `WORKSHOP_DB_PORT` | its port | 5432 |
| `WORKSHOP_DB_USER` | the user | the service doesn't start |
| `WORKSHOP_DB_NAME` | the database | the user's name |
| `WORKSHOP_DB_PASSWORD` | the password | none is sent |

A missing user, or a port that isn't one, is a `Fail` that names the variable.

**The password** is a `Secret` ([chapter 13](13-a-service-that-remembers.md)), which no message shows. The sign-in is by SCRAM-SHA-256, which never sends it. The connection itself is not encrypted: there is no TLS yet. So the database should be on the same machine or a private network.

With the tables made, start it:

```sh
$ WORKSHOP_DB_USER=workshop WORKSHOP_PORT=8080 stitchwort run workshop.sw
listening on 127.0.0.1:8080
```

In another terminal:

```sh
$ curl localhost:8080/jobs -d '{"bike":"tandem","owner":"ada"}'
1
$ curl localhost:8080/jobs/1/finish -d '{"pence":4000}'
"tandem"
$ curl localhost:8080/jobs/1/finish -d '{"pence":4000}'
{"code":"already_finished","message":"that job was finished before"}
$ curl localhost:8080/takings
"4000"
```

Stop the database under the service and the next request is a 500, with the reason in the service's log and not in the answer (`500 GET /takings: can't reach the database: can't connect: Refused`). Start the database again and the request after that is answered: the service connected again by itself.

**In a project of your own** the one file becomes a few, one for each namespace ([chapter 6](06-namespaces-and-library.md)). These are enough to begin with:

```
stitchwort.yaml                    one line: sources: [src]
migrations/0001_workshop.sql       the tables
src/Workshop/Migrate.sw            namespace Workshop.Migrate, the program that runs the migrations
src/Workshop/Schema.sw             namespace Workshop.Schema, written by that program
src/Workshop/Service.sw            namespace Workshop.Service, everything else, with
                                   import Workshop.Schema (Schema)
```

Give no namespace the name of a table. In a project with a `namespace Jobs`, `Jobs.table` means something in that namespace, and declaring it anywhere else is an error (`E-FOREIGN-NAMESPACE`). `Workshop.Jobs` is no trouble.

A program is then run by its full name, from the project's folder:

```sh
$ stitchwort run Workshop.Migrate.main -- schema 127.0.0.1 5432 workshop migrations src/Workshop/Schema.sw Workshop.Schema
$ stitchwort run Workshop.Migrate.main -- apply 127.0.0.1 5432 workshop workshop migrations
$ stitchwort test
$ WORKSHOP_DB_USER=workshop stitchwort run Workshop.Service.main
```

The first line works before there is a schema, because `Workshop.Migrate` uses none of the other files.

## The service grows

The workshop takes on mechanics, and wants to know who has which job, and since when. That is a new table, and two new columns on an old one, so it is a second file beside the first, [0002_mechanics.sql](examples/workshop-mechanics/migrations/0002_mechanics.sql):

```sql
create table mechanics (
  id bigint generated always as identity primary key,
  name text not null unique
);

alter table jobs add column mechanic bigint references mechanics (id);
alter table jobs add column taken timestamptz;
```

The first file has run, so it is never edited again. What to do now, in order:

1. Write the schema again, from both files:

   ```sh
   $ stitchwort run workshop-migrate.sw -- schema 127.0.0.1 5432 workshop workshop-mechanics/migrations Schema.sw
   wrote Schema.sw: 3 tables
   ```

2. Check the program, and fix what no longer fits. `tablesFit` fails and names the columns `jobs.mechanic` and `jobs.taken`, and the new table `mechanics`, which needs its table value and a place in `Tables.all`. Once `Job` has the fields, each place that builds a `Job` fails too, until it gives them.
3. Run the tests: they need no database.
4. Stop the old service and run the new file on the real database. `apply` skips the first file, which it has recorded:

   ```sh
   $ stitchwort run workshop-migrate.sw -- apply 127.0.0.1 5432 workshop workshop workshop-mechanics/migrations
   0002_mechanics.sql: run and recorded, in one transaction
   ```

5. Start the new service.

If the change brings a new rule, the old rows may break it, and no step above says so: [The rows that are there](15-a-rule-about-every-request.md#the-rows-that-are-there).

Started before step 4, the new service stops and says that `0002_mechanics.sql` has not been run. The old service can also go on running during step 4, beside most migrations that only add something: [When it is in use](#when-it-is-in-use) says which.

### A column that may be null, and a unique one

The new parts are in a second program, [examples/workshop-mechanics.sw](examples/workshop-mechanics.sw), which has only what is new and the tables it needs. In the real service they go beside the old routes.

<!-- snippet: workshop-mechanics.sw#records -->
```stitchwort
--| Someone who mends bicycles. No two have the same name.
@[sql]
type Mechanic = { id: Nat, name: Text }

--| A bicycle left for repair. `mechanic`, and when the job was `taken` on,
--| are `None` until somebody takes it on.
@[sql]
type Job = {
  id: Nat,
  bike: Text,
  owner: Text,
  done: Bool,
  mechanic: Option Nat,
  taken: Option Instant
}

--| What a finished job cost, in pence.
@[sql]
type Charge = { job: Nat, pence: Nat }

type Shop = { mechanics: List Mechanic, jobs: List Job, charges: List Charge }
```

A column that may be null is an `Option`: `mechanic: Option Nat` is `None` until somebody takes the job on. A column that is `not null` is the plain type.

`taken` is a moment, an `Instant` (`stitchwort doc Instant`), in a `timestamptz` column: always UTC, to the microsecond. A day with no time is a `Date`, in a `date` column.

A type of your own is a column with one line. For `type JobId = new Nat` it is `instance JobId.stored: Sql.Stored JobId := Sql.Stored.through .value JobId (id => byComputing)` (`stitchwort doc Std.Sql.Stored.through`). A type that is one of a few words has [a line of its own](#a-column-of-a-few-words).

<!-- snippet: workshop-mechanics.sw#tables -->
```stitchwort
--| A job may have a mechanic: `jobs.mechanic` refers to `mechanics.id`.
def Shop.mechanicOf: Sql.Link Shop Job Mechanic := Sql.link .jobs .mechanic (to := .mechanics) (key := .id)

def Mechanics.table: Sql.Table Shop Mechanic :=
  Sql.table .mechanics (key := .id) |> .withMade .id |> .withUnique .name |> .referredToBy Shop.mechanicOf

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id) |> .withMade .id |> .refersBy Shop.mechanicOf |> .referredToBy Shop.chargeOf
```

`.withUnique .name` is the `unique` of the migration. The link from a job to its mechanic is written as the one from a charge to its job was, though it starts from a column that may be null: a job with no mechanic refers to nothing, and is allowed. `jobs` now has a link in each direction, so it has both pipes. `Charges.table` is as before.

<!-- snippet: workshop-mechanics.sw#waiting -->
```stitchwort
--| The unfinished jobs nobody has taken on, the oldest first.
def waiting: Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .whereIs .done False |> .where .mechanic Sql.isNull |> .orderBy .id

--| How many jobs were taken on each day. A day is UTC's.
def takenPerDay: Sql.Ordered Shop (Sql.Group (Option Date) Nat) (Sql.Group (Option Date) Nat) :=
  Jobs.table.all |> .where .taken Sql.notNull |> .groupBy (Sql.dayOf .taken) Sql.count |> .ordered Sql.byKey.ascending

--| How many jobs were taken on in each month, a month being its first day.
def takenPerMonth: Sql.Ordered Shop (Sql.Group (Option Date) Nat) (Sql.Group (Option Date) Nat) :=
  Jobs.table.all |> .where .taken Sql.notNull |> .groupBy (Sql.monthOf .taken) Sql.count |> .ordered Sql.byKey.ascending
```

`Sql.isNull` finds the nulls. To compare with a value, give an `Option`: `.whereIs .mechanic (Some 2)`. A null passes neither a test nor its `.not`, as in SQL.

In an order a null comes last going up and first going down. So the newest by `Sql.descending .taken` is a job with no date, if there is one. Leave those out first, with `.where .taken Sql.notNull`.

`Sql.dayOf` is the day a moment is on, by UTC's midnights and not the database's time zone. For a day somewhere else, ask from its first moment up to the next day's: `.where .taken (Sql.atLeast (Some midnight)) |> .where .taken (Sql.lessThan (Some nextMidnight))`.

`Sql.monthOf` and `Sql.yearOf` are the month and the year, of a moment or of a column of days. Each is a `Date`, the first day of the month or the year, so 24 December 2026 is in the month `2026-12-01`. Its `.month` and `.year` are the numbers. A month with no jobs has no row.

A unique column is there for its clash:

<!-- snippet: workshop-mechanics.sw#handlers -->
```stitchwort
@[json]
type Hire = { name: Text }

--| Takes a mechanic on. The database refuses a name somebody has.
def hired (hire: Hire): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Mechanics.table.add (id => { id, name = hire.name })).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "name_taken" "there is a mechanic of that name"
    | Err _ => Http.refuse Status.conflict "not_hired" "the mechanic could not be added"

--| Gives a job to a mechanic, now: 404 for no such job, 409 for no such mechanic.
def given (job mechanic: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  let take := [Sql.to .mechanic (Some mechanic), Sql.to .taken (Some (Clock.now ()))]
  match (Jobs.table.setExisting take .id (Sql.is job)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_job" "no job has that number"
    | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number"
```

**No need to look first.** `hired` doesn't ask whether the name is there. The database decides, so two requests with one name can't both be saved: the second is `Taken "mechanics"`, a 409. `Taken` also stands for a primary key that is taken. It names the table and not the column.

`given` doesn't look for the job either. If it isn't there, `setExisting` is refused with `NoSuchRow`, and that is the 404. With a plain `set` it would be a 204.

The time is the service's `Clock.now ()` and not SQL's `now()`, so a test sets it, with `Clock.fixed`. `Http.noContent` is a 204, an answer with no body.

The test runs the service on the model, as before (`statuses` is `served` with only the status codes kept):

<!-- snippet: workshop-mechanics.sw#statuses -->
```stitchwort
test "a name that is taken is a 409, whichever way the database answers" :=
  let hire := Http.Test.post "/mechanics" ({ name = "kit" }: Hire)
  statuses Kept [hire, hire] == [201, 409] ∧ statuses Reversed [hire, hire] == [201, 409]
```

**A delete, from the route to the answer.** A mechanic who leaves is taken off the list, unless a job still refers to them. The code is in [examples/workshop-leaving.sw](examples/workshop-leaving.sw):

<!-- snippet: workshop-leaving.sw#leaving -->
```stitchwort
def Paths.mechanic: Path Nat := Path.from "mechanics" |> .hole (Hole.nat "id")

--| Takes a mechanic off the list: 404 for no such mechanic, and 409 for one
--| whose name is on a job, since the job refers to the mechanic.
def left (id: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Mechanics.table.deleteExisting .id (Sql.is id)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_mechanic" "no mechanic has that number"
    | Err (StillUsed _ _ _) => Http.refuse Status.conflict "has_jobs" "that mechanic is on a job"
    | Err _ => Http.refuse Status.conflict "not_removed" "the mechanic could not be removed"
```

The route is `Route.on Delete Paths.mechanic left`. `Delete` is imported from `Std.Http.Method`, as `Post` is. Here too there is nothing to read first: the write itself says which of the three it was. The test, with the numbers in the addresses:

<!-- snippet: workshop-leaving.sw#leaving-test -->
```stitchwort
test "a mechanic leaves once; one with a job stays" :=
  statuses ([1, 1, 2].map (id => Http.Test.to Delete Paths.mechanic id)) == [204, 404, 409]
```

**Unique together.** A stockroom keeps how many pieces of an item are in a room. An item is in many rooms, and a room has many items, but the two together are one row. In the migration that is `unique (item, room)`, and in the program ([examples/stockroom.sw](examples/stockroom.sw)):

<!-- snippet: stockroom.sw#unique-all -->
```stitchwort
--| An item is in a room once: `unique (item, room)`.
def Stocks.table: Sql.Table Firm Stock :=
  Sql.table .stock (key := .id) |> .withMade .id |> .withUniqueAll (.item, .room)
```

The order is the migration's. A third column goes in a list: `.withUniqueAll (.hall, .row) (more := [Sql.field .seat])`. Give such a table a number of its own as its key, as here: writes and the laws of the next chapter find a row by one column. An add, a `set` or a `change` that breaks the constraint is `Taken`.

**A table of history** often names rows that may be deleted later: a move of stock names a room, and the room may close. With a foreign key on that column, no room that was ever used can be deleted. There are two ways out, and the choice is yours:

- *No foreign key.* The column is a plain number, and the migration says why. The room can go and its moves stay. But the database no longer checks the number, and a join leaves out the moves whose room is gone. If people read the history, keep the room's name in it too.
- *Keep the room.* It gets a column `closed`, null until it closes, and nothing is deleted. The key and the joins stay whole. But every query for the rooms in use must leave out the closed ones.

### Two numbers that could change places

`given` takes the job's number and the mechanic's, and both are a `Nat`. Exchange them in the route and the program checks. So may its theorems, as [chapter 15](15-a-rule-about-every-request.md#a-service-that-somebody-else-proved) shows. A type for each ([chapter 3](03-data.md)) prevents it ([examples/two-ids.sw](examples/two-ids.sw)):

<!-- snippet: two-ids.sw#ids -->
```stitchwort
@[json, json.digits]
type JobId = new Nat

@[json, json.digits]
type MechanicId = new Nat

instance JobId.stored: Sql.Stored JobId := Sql.Stored.through .value JobId (id => byComputing)
instance MechanicId.stored: Sql.Stored MechanicId := Sql.Stored.through .value MechanicId (id => byComputing)

def MechanicId.hole: Hole MechanicId := (Hole.nat "mechanic").as "MechanicId" MechanicId .value
```

In JSON, in a column and in an address each is a plain number, as before. In the program it is a `JobId` or a `MechanicId`, wherever a row, a link, a body, a path or a query has one:

<!-- snippet: two-ids.sw#tasks -->
```stitchwort
--| A mechanic's part in a job, of which a job may have several.
@[sql]
type Task = { id: Nat, job: JobId, mechanic: MechanicId }

type Shop = { jobs: List Job, mechanics: List Mechanic, tasks: List Task }

def Shop.taskJob: Sql.Link Shop Task Job := Sql.link .tasks .job (to := .jobs) (key := .id)
def Shop.taskMechanic: Sql.Link Shop Task Mechanic := Sql.link .tasks .mechanic (to := .mechanics) (key := .id)
```

<!-- snippet: two-ids.sw#handlers -->
```stitchwort
@[json]
type Assigning = { job: JobId, mechanic: MechanicId }

def assigned (job: JobId) (mechanic: MechanicId): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Tasks.table.add (id => { id, job, mechanic })).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.conflict "not_assigned" "there is no such job or no such mechanic"

def jobsOf (mechanic: MechanicId): {Sql Shop, Fail} Response :=
  Http.ok ((Tasks.table.all |> .whereIs .mechanic mechanic |> .orderBy .id).fetch.map .job)

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "tasks" |> .body Assigning) (task => assigned task.job task.mechanic),
      Route.on Get (Path.from "mechanics" |> .hole MechanicId.hole |> .at "jobs") jobsOf
    ]
    request
```

The wrong order is now an error where it is written, in a route or in a proof:

<!-- output: check errors/ids-exchanged.sw -->
```
[E-TYPE-MISMATCH] Error: type mismatch
   ╭─[ errors/ids-exchanged.sw:6:65 ]
   │
 6 │ def asked (job: JobId) (mechanic: MechanicId): Text := assigned mechanic job
   │                                                                 ────┬───
   │                                                                     ╰───── expected `JobId`, but this has type `MechanicId`
   │
   │ Note: this argument and the one after it fit in the other order
───╯
1 error: in `asked`
```

Do this from the start if your handlers take numbers of two things or more: later it means changing nearly every signature that has one. In a service with one kind of number there is nothing to exchange, and a `Nat` is simpler. (The workshop's other programs keep to `Nat`, to stay short.) Some things to know:

- **A key that the database numbers stays a `Nat`**, because `.withMade` takes no other column. A link from a `JobId` to it is allowed. Where the program goes from one to the other you say so: `JobId job.id` for a job you have read, and `.whereIs .id task.job.value` to find a task's job.
- **To sort by such a column, or compare it with `Sql.atLeast` and its like,** takes one more line, `instance JobId.ranked: Sql.Ranked JobId := Sql.Ranked.through .value (id => byComputing)`. The proof in it says that a `JobId` is written in its column as its number is, so the database sorts the two alike.
- **In a proof**, `Sql.isHolds .job job task (_ => byComputing)` says that a query for one job finds a task just when `task.job == job`, as `Sql.isHoldsNat` says it of a plain number.
- **A column that may be null** takes [an instance of `Sql.Plain`](../../examples/accept/sql-own-types.sw).
- **Two numbers of one kind can still change places**, such as the two shelves of a move. For those there is only a test, with [numbers that differ](15-a-rule-about-every-request.md#a-service-that-somebody-else-proved).

### A rule about one row

A booking ends after it starts. In the migration that is `constraint ends_after_start check (starts < ends)`, and in the program one line of the table, with the same name ([examples/hall.sw](examples/hall.sw)):

<!-- snippet: hall.sw#check -->
```stitchwort
--| A booking of a room, from one hour of the day to another.
@[sql]
type Booking = { id: Nat, room: Nat, starts: Nat, ends: Nat }

--| In the migration: `constraint ends_after_start check (starts < ends)`.
def Bookings.table: Sql.Table Hall Booking :=
  Sql.table .bookings (key := .id)
    |> .withMade .id
    |> .withCheck "ends_after_start" (booking => booking.starts < booking.ends)
```

A write that would leave a row that breaks the rule is refused, on the model and on PostgreSQL alike, and nothing is saved. The clash is `CheckFails`, with the names of the table and the rule. It is the caller's mistake, so the answer is a 422:

<!-- snippet: hall.sw#check-handler -->
```stitchwort
def book (room starts ends: Nat): Sql.Add Hall := Bookings.table.add (id => { id, room, starts, ends })
def startAt (id starts: Nat): Sql.Write Hall := Bookings.table.set [Sql.to .starts starts] .id (Sql.is id)

--| 204 for a write that was saved, and 422 for times that can't be.
def answered: Result a Sql.Clash → {Throw ApiError} Response
  | Ok _ => Http.noContent
  | Err (CheckFails _ _) => Http.refuse Status.unprocessable "bad_times" "a booking ends after it starts"
  | Err _ => Http.refuse Status.conflict "not_saved" "the booking could not be saved"

def booked (room starts ends: Nat): {Sql Hall, Fail, Throw ApiError} Response := answered (book room starts ends).save
def moved (id starts: Nat): {Sql Hall, Fail, Throw ApiError} Response := answered (startAt id starts).save
```

A `set` is judged by what the row will be. `startAt` gives only the start, and the rule compares it with the end that the row has:

<!-- snippet: hall.sw#check-test -->
```stitchwort
def hall: Hall := { bookings = [{ id = 1, room = 4, starts = 10, ends = 12 }] }

test "a booking that ends before it starts is refused, a new one or an old one moved" :=
  (book (room := 4) (starts := 15) (ends := 15)).run 0 hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ (startAt (id := 1) (starts := 12)).apply hall == Err (CheckFails "bookings" "ends_after_start")
    ∧ (startAt (id := 1) (starts := 11)).apply hall |> .isOk
```

The program runs the rule itself, before it writes. For a `set` it first reads the rows that will change, all of them, in the write's own transaction. So two callers who move the start and the end at the same moment can't break the rule between them.

If the check is in the migration already, you needn't write the line yourself. Where a check compares columns with each other, or with a number or a text, the schema file has the line as a comment, with the constraint's name: `bookings: |> .withCheck "ends_after_start" (row => row.starts < row.ends)`. Copy it to the table. For a check that lists words it suggests a `Spelling` ([A column of a few words](#a-column-of-a-few-words)), and for any other check nothing.

Keep the constraint in the migration too: it holds for every other program that writes to the table. When the service starts, a note names a rule that the database has no check for, and a check that no table declares (but for one that lists the words of a column's type). But nothing compares what the two say. If the database's is stricter, a write it refuses is a 500, and the log has the constraint's name. If yours is stricter, the database may hold rows that break it: they can be read and deleted, and a change must put them right.

In SQL a check whose answer is null passes. Here a column that may be null is an `Option`, so say what `None` means: `(booking => booking.ends.all (ends => booking.starts < ends))` allows a booking with no end yet.

A rule that reads the number the database makes says so: `.withCheck "three_digits" (badge => 100 ≤ badge.id && badge.id ≤ 999) (readsNumber := True)`. A new row is then judged once it has its number, and taken back if it breaks the rule. Every other rule is judged before anything is sent.

A rule about several rows, such as "no two bookings overlap", is not one of these. Read the rows in a transaction and then write, as in [Two requests at once](#two-requests-at-once).

### A column of a few words

A role is `owner`, `mechanic` or `visitor`, and nothing else. [Chapter 12](12-write-a-service.md#the-types-that-cross-the-wire) writes the words once, as `Role.spelling`. One more line makes the type a column ([examples/crew.sw](examples/crew.sw)):

<!-- snippet: crew.sw#column -->
```stitchwort
instance Role.stored: Sql.Stored Role := Role.spelling.stored

--| In the migration: `role text not null check (role in ('owner', 'mechanic', 'visitor'))`.
@[sql]
type Member = { id: Nat, name: Text, role: Role }

type Crew = { members: List Member }

def Members.table: Sql.Table Crew Member := Sql.table .members (key := .id)
```

`.where .role (Sql.is Mechanic)` then works as for any column. For a column that may be null, an `Option Role`, add `instance Role.plain: Sql.Plain Role := Role.spelling.plain`.

**Words that somebody else may add to.** The words of another company's API may grow, so their type has a constructor for the rest, `@[json.other]` ([chapter 6](06-namespaces-and-library.md)). Its spelling is one line, a `Spelling.Open`, with the words that `@[json]` gives it ([examples/words-that-grow.sw](examples/words-that-grow.sw)):

<!-- snippet: words-that-grow.sw#column -->
```stitchwort
--| What became of a refund. The payment company may add words to these.
@[json, json.names "snake_case"]
type Status = | Pending | Succeeded | @[json.other] Other (word: Text)

def Status.spelling: Spelling.Open Status := Json.openSpelling Other cases

instance Status.stored: Sql.Stored Status := Status.spelling.stored

--| In the migration: `status text not null`, with no check that lists the words.
@[sql]
type Refund = { id: Text, status: Status }

type Desk = { refunds: List Refund }

def Refunds.table: Sql.Table Desk Refund := Sql.table .refunds (key := .id)

def Paths.refunds: Path (Option Status) := Path.from "refunds" |> .query (Hole.openSpelled "status" Status.spelling)
```

Write the line as it is here: your constructor's name, then `cases`, which proves that every other constructor is one of the known words. Conditions are those of any column: `.whereIs .status Pending`. `Hole.openSpelled` takes any word, so a misspelt `?status=pendign` is a search that finds nothing, and not a 400.

One value has no word of its own: `Other "pending"`. Stored as `pending` it would come back as `Pending`, so a column refuses it, as it does a number that is too large, and the log says which word it was. To make a value from a text, use `Status.spelling.read`, which never gives one:

<!-- snippet: words-that-grow.sw#refused -->
```stitchwort
test "any word is stored, but `Pending` isn't written as another word" :=
  ["pending", "under_review"].map Status.spelling.read == [Pending, Other "under_review"]
    ∧ (Refunds.table.insert { id = "rf_1", status = Other "under_review" }).refused == None
    ∧ (Refunds.table.insert { id = "rf_1", status = Other "pending" }).refused
      == Some (CantHold "refunds" "status" (WordOfAnother "pending"))
```

**Some of the words.** For a query about a few of the roles, don't list them in the query. `Sql.isIn [Owner, Mechanic]` is right today, and says nothing on the day a role is added: the new one is left out, and no check, theorem or test need notice. Write a function that answers for each role, and filter the type's own values with it:

<!-- snippet: crew.sw#some -->
```stitchwort
--| Whether somebody with this role has a key to the workshop.
def Role.hasKey: Role → Bool
  | Owner => True
  | Mechanic => True
  | Visitor => False

def keyHolders: Sql.Ordered Crew Member Member :=
  Members.table.all |> .where .role (Sql.isIn (Role.spelling.values.filter .hasKey)) |> .orderBy .id
```

A role that is added is then an error at `Role.hasKey` (`E-NONEXHAUSTIVE`) until somebody has said which it is. So don't give such a function a last line `| _ => False`.

A text in the database that is none of the words is never read as some other role. The request fails (a 500), and the log says which column and which word: `members.role: "boss" is no word of the type here, whose words are "owner", "mechanic" or "visitor"`.

Put the check in the migration, and the build compares it with the type. After a new role in the program and no migration for it, `tablesFit` ([The first migration, and the schema](#the-first-migration-and-the-schema)) no longer holds, and says `members.role: the schema's check refuses "apprentice", a word of the type here: add it to the check in a migration`. This is done for a check that does nothing but list words, on a `text` or a `varchar` column. Any other is left to you.

### A change to some of the fields

A `PATCH` names the fields to change and leaves out the rest. So a key has three states: left out, `null`, or a value. An `Option` has only two, and reads a key left out as `null`. The library has a type for each kind of field ([examples/workshop-customers.sw](examples/workshop-customers.sw)):

<!-- snippet: workshop-customers.sw#types -->
```stitchwort
@[sql]
type Customer = { id: Nat, name: Text, email: Option Text, version: Nat }

--| What to change. `version` is that of the customer the caller read.
@[json]
type CustomerPatch = {
  version: SafeNat,
  name: Json.Replace Text,
  email: Json.Patch Text
}
```

- `Json.Patch` is for a field that may be empty. `null` clears it.
- `Json.Replace` is for a field that always has a value. `null` is refused.

Neither needs a default. Each has a method `on`, which gives the field's value after the patch, from the one it has now:

<!-- snippet: workshop-customers.sw#handler -->
```stitchwort
def Customer.patched (customer: Customer) (patch: CustomerPatch): Customer := {
  id = customer.id,
  name = patch.name.on customer.name,
  email = patch.email.on customer.email,
  version = customer.version + 1
}

--| Answers the new version: 404 for no such customer, and 409 if somebody
--| changed the customer after the caller read it.
def changed (id: Nat) (patch: CustomerPatch): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    match (Customers.table.all |> .whereIs .id id).first.fetch with
      | None => Http.refuse Status.notFound "no_such_customer" "no customer has that number"
      | Some customer =>
        if patch.version.toNat != customer.version then
          Http.refuse Status.conflict "changed_since" "somebody changed the customer after that version"
        let new := customer.patched patch
        match (Customers.table.change new).save with
          | Ok _ => Http.ok [codec := Json.digits] new.version
          | Err _ => Http.refuse Status.conflict "not_saved" "the customer could not be saved")
```

Two people may read the same customer and each send a change. The second would undo the first without knowing it. So the caller says which `version` it read, and an old one is a 409: read again, then decide. The check and the write are in one transaction, or a third change could come between them.

<!-- snippet: workshop-customers.sw#tests -->
```stitchwort
def shop: Shop := { customers = [{ id = 1, name = "ada", email = Some "ada@example.org", version = 3 }] }

--| Customer 1 after the request, and the answer.
def after (body: Text): (List Customer, Nat, Text) :=
  let (shop, answer) := Sql.onModel shop Kept (() =>
    let response := Http.answer respond { Http.Test.postText "/customers/1" body | method = Patch }
    (response.status.code, response.body.toText.getOr ""))
  (shop.customers, answer)

test "only what the body names is changed" :=
  after "{\"version\":3,\"name\":\"Ada\"}"
    == ([{ id = 1, name = "Ada", email = Some "ada@example.org", version = 4 }], 200, "4")

test "null clears the e-mail address" :=
  after "{\"version\":3,\"email\":null}" == ([{ id = 1, name = "ada", email = None, version = 4 }], 200, "4")

test "a name can't be cleared, and an old version changes nothing" :=
  after "{\"version\":3,\"name\":null}"
    == (
      shop.customers,
      400,
      "{\"code\":\"bad_body\",\"message\":\"name: null isn't a value here: leave the key out to change nothing\"}"
    )
    ∧ (after "{\"version\":2,\"name\":\"Ada\"}").snd.fst == 409
```

### A join, and a total for each group

Who has which bicycle is in two tables:

<!-- snippet: workshop-mechanics.sw#joins -->
```stitchwort
@[json]
type Assigned = { bike: Text, mechanic: Text, taken: Option Instant }

--| Each job somebody has taken on, with the mechanic's name and when.
def assigned: Sql.Ordered Shop (Sql.Joined Job Mechanic) Assigned :=
  Jobs.table.all.join Mechanics.table.all Shop.mechanicOf.toTarget
    |> .ordered (Sql.ofLeft .id).ascending
    |> .select
      (Sql.Choice.of (bike mechanic taken => { bike, mechanic, taken })
        |> .with (Sql.ofLeft .bike)
        |> .with (Sql.ofRight .name)
        |> .with (Sql.ofLeft .taken))
```

`a.join b on` is each row of `a` with each row of `b` that goes with it, by the link. To narrow either side, put its `.whereIs` on that side's query before joining.

A row of the join is a `Sql.Joined Job Mechanic`, so a column needs its side: `Sql.ofLeft .bike` is the job's, `Sql.ofRight .name` the mechanic's. The field of the pair does as well: `Sql.ascending (.left.id)` is `(Sql.ofLeft .id).ascending`.

`.select` picks the columns to answer. It takes a `Sql.Choice`: the function that builds the answer, then one `.with` for each of its arguments, in order. Without a `select` the answer is the pairs, with `.left` and `.right`. (In JSON, a field that is `None`, as `taken` may be, is left out.)

A job with no mechanic is in no row of this join, as in SQL. `leftJoin` keeps it, with `None` on the right. A column of that side is then `Sql.ifAny .name`, the name as an `Option`.

When only one side is wanted, `whereNone` and `whereAny` do without a join:

<!-- snippet: workshop-mechanics.sw#free -->
```stitchwort
--| The mechanics with no unfinished job.
def free: Sql.Query Shop Mechanic :=
  Mechanics.table.all |> .whereNone (Jobs.table.all |> .whereIs .done False) Shop.mechanicOf.fromTarget

--| The mechanics who have ever had a job of this owner's, each once.
def knownTo (owner: Text): Sql.Query Shop Mechanic :=
  Mechanics.table.all |> .whereAny (Jobs.table.all |> .whereIs .owner owner) Shop.mechanicOf.fromTarget
```

A mechanic who has had two of an owner's jobs is in `knownTo` once, where a join would give two rows.

<!-- snippet: workshop-mechanics.sw#groups -->
```stitchwort
--| What each owner has paid in all, in pence, the most first.
def spent: Sql.Ordered Shop (Sql.Group Text Int) (Sql.Group Text Int) :=
  Charges.table.all.join Jobs.table.all Shop.chargeOf.toTarget
    |> .groupBy (Sql.ofRight .owner) (Sql.ofLeft .pence).sumOrZero
    |> .ordered Sql.byTotal.descending
    |> .thenBy Sql.byKey.byCodePoint.ascending
```

`groupBy` takes the column to group by and the total to take of each group: `Sql.count`, or a column's `.sum`, `.sumOrZero`, `.least` or `.greatest`. A row of the answer is a `Sql.Group`, with a `key` and a `total`, and `Sql.byKey` and `Sql.byTotal` put the groups in order. On one table there are no sides, and the column is `Sql.the .pence`, as in `takings`.

To group by two columns, as in jobs per mechanic per day, give `groupByAll` both: `.groupByAll (Sql.the .mechanic, Sql.dayOf .taken) Sql.count`. A group's `key` is then the pair, and `Sql.byKey.first` and `Sql.byKey.second` put the groups in order.

`.having .total (Sql.atLeast 2)` after `groupBy` keeps the groups whose total passes a test.

**Two columns together.** The database can add two numbers of a row, or take one from the other. With invoices that have a `total` and what is `paid`, this is the list with the most left to pay first:

`Invoices.table.all.ordered ((Sql.the .total).minus (Sql.the .paid)).descending`

`.plus` is the sum. Either can also be chosen, grouped by and added up, as a column can, and two columns are compared by their difference: `.whereThat (((Sql.the .total).minus (Sql.the .paid)).passes (Sql.moreThan 0))` keeps the invoices with something left. Three things to know:

- The result is an `Int`. Where 95 is paid of 80 it is -15, and not the 0 that a `Nat` would stop at.
- Of two columns that may be null it is an `Option Int`, null where either is. To count a null as nothing, write `(Sql.the .discount).orZero`; you have to when the other column can't be null.
- A sum too large for the database's `bigint` is an error from the database, never another number. A difference of two `Nat` columns always fits.

**What other tables come to, beside each row.** Often what is paid is no column but rows of a table of its own, and what was credited is in another. Joining an invoice with both would count each payment once for every credit note. `Sql.WithTotals` gives each row the totals of the rows that go with it, in a record of yours:

<!-- snippet: ../../../examples/accept/sql-accounts.sw@Account,accounts,left,owedBy -->
```stitchwort
type Account = { invoice: Invoice, paid: Int, credited: Int }

def accounts: Sql.WithTotals Books Invoice Account Account :=
  Sql.WithTotals.of (invoice paid credited => { invoice, paid, credited })
    |> .each .invoice Invoices.table.all
    |> .with .paid Payments.table.all Books.paymentOf.fromTarget (Sql.the .amount).sumOrZero
    |> .with .credited Credits.table.all Books.creditOf.fromTarget (Sql.the .amount).sumOrZero

def left: Sql.Expr Account Int := (Sql.the .invoice.total).minus (Sql.the .paid) |> .minus (Sql.the .credited)

def owedBy (customer: Text): Sql.Ordered Books Account Account :=
  accounts.query.where .invoice.customer (Sql.is customer)
    |> .whereThat (left.passes (Sql.moreThan 0))
    |> .ordered left.descending
    |> .thenBy (Sql.ascending .invoice.id)
```

`Sql.WithTotals.of` takes the function that makes the record. `.each` says which rows it is for. Each `.with` then fills one field: from which rows, how they go with the invoice (the link, from its target's side), and which total of them. `accounts.query` is a query like any other. Its rows are the invoices, each of them once, and it is narrowed, sorted and [paged](#a-page-at-a-time) by any field of the record, by `.invoice.customer` as by `left`. It is sent as one statement.

- An invoice with no payments has 0 paid, by `sumOrZero` or `Sql.count`. `.sum`, `.least` and `.greatest` are `None` there.
- What `.with` takes is a query, so it may be narrowed: this year's payments in one field, and all of them in another.
- The database adds up the payments for each invoice it looks at, and may do it again for each place that names the sum, so give `payments` an index on `invoice`.
- `accounts.rowsKept` says that no invoice is lost or comes twice, and `accounts.found` what each record is made of. In [examples/accept/sql-accounts.sw](../../examples/accept/sql-accounts.sw) they prove that everything `owedBy` lists is one of the customer's invoices, with something left to pay.

A report often wants several totals of each group, and a row of it: how many jobs each owner has brought, how many of them were taken on, and the newest. The totals go into a record, each beside its field, and one statement answers them all. `firstOfEach` gives a row of each group, the first in the orders listed:

<!-- snippet: workshop-mechanics.sw#report -->
```stitchwort
type Custom = { jobs: Nat, taken: Nat, last: Option Instant }

--| How many jobs there are, how many of them somebody took on, and when the
--| last of those was.
def custom: Sql.Total Job Custom :=
  Sql.Totals.of (jobs taken last => { jobs, taken, last })
    |> .with .jobs Sql.count
    |> .with .taken (Sql.the .taken).counted
    |> .with .last (Sql.the .taken).greatest
    |> .total

--| The owners who have brought two jobs or more, the most first.
def regulars: Sql.Ordered Shop (Sql.Group Text Custom) (Sql.Group Text Custom) :=
  Jobs.table.all
    |> .groupBy (Sql.the .owner) custom
    |> .having .total.jobs (Sql.atLeast 2)
    |> .ordered (Sql.descending .total.jobs)
    |> .thenBy Sql.byKey.byCodePoint.ascending

--| Each owner's newest job.
def newest: Sql.Query Shop Job := Jobs.table.all |> .firstOfEach (Sql.the .owner) [Sql.descending .id]
```

A group's `total` is then the record, and `.total.jobs` is one of them, to bound or to order by. `(…).counted` counts the rows with a value in the column. A total that is a text is compared by code point: `.havingThat ((Sql.byCodePoint .total.name).lessThan (Some "m"))`.

`newest` is a query like any other: narrow it further, join it, put it in order. Where the orders leave two rows level, the row's columns settle it, so the model and the database answer the same one. For what this can't say, fetch the rows and count them in the handler, or write the SQL, if [the list of what a text may say](#sql-text) allows it.

These queries run on the model like any other. A group exists only if some row is in it, so `cy`, who has paid nothing, is not in the list with a 0:

<!-- snippet: workshop-mechanics.sw#tests -->
```stitchwort
def morning: Instant := Instant.at (Date.of 2026 12 23) 9 30 0
def lateThatDay: Instant := Instant.at (Date.of 2026 12 23) 23 59 59
def nextMorning: Instant := Instant.at (Date.of 2026 12 24) 8 0 0

def shop: Shop := {
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  jobs = [
    { id = 1, bike = "red tourer", owner = "ada", done = True, mechanic = Some 2, taken = Some morning },
    { id = 2, bike = "tandem", owner = "ada", done = True, mechanic = Some 1, taken = Some lateThatDay },
    { id = 3, bike = "blue folder", owner = "bob", done = True, mechanic = Some 2, taken = Some nextMorning },
    { id = 4, bike = "trike", owner = "cy", done = False, mechanic = None, taken = None }
  ],
  charges = [{ job = 1, pence = 2500 }, { job = 2, pence = 4000 }, { job = 3, pence = 900 }]
}

test "a job nobody has taken on is waiting, and in no line of the join" :=
  waiting.run shop |> .map .bike == ["trike"]
    ∧ assigned.run shop |> .map .bike == ["red tourer", "tandem", "blue folder"]

test "jobs taken on each day, a second before midnight being the day before" :=
  takenPerDay.run shop
    == [{ key = Some (Date.of 2026 12 23), total = 2 }, { key = Some (Date.of 2026 12 24), total = 1 }]

test "jobs taken on each month" := takenPerMonth.run shop == [{ key = Some (Date.of 2026 12 1), total = 3 }]

test "mechanics with nothing to do, and those who have had an owner's job" :=
  let reopened := (Jobs.table.set [Sql.to .done False] .id (Sql.is 2)).leaves shop
  free.run reopened |> .map .name == ["sam"]
    ∧ (knownTo "ada").run shop |> .map .name == ["mo", "sam"]
    ∧ (knownTo "bob").run shop |> .map .name == ["sam"]

test "each owner's total; cy, with no charge, has no group" :=
  spent.run shop == [{ key = "ada", total = 6500 }, { key = "bob", total = 900 }]
```

On the database of [Running it](#running-it), once the second migration has run and `stitchwort run workshop-mechanics.sw` is started with the same `WORKSHOP_DB_USER`:

```sh
$ curl localhost:8080/mechanics -d '{"name":"mo"}'
1
$ curl localhost:8080/mechanics -d '{"name":"mo"}'
{"code":"name_taken","message":"there is a mechanic of that name"}
$ curl -X POST localhost:8080/jobs/1/mechanic/1
$ curl localhost:8080/jobs/assigned
[{"bike":"tandem","mechanic":"mo","taken":"2026-12-24T09:30:12.481207Z"}]
$ curl localhost:8080/owners/spent
["ada: 4000"]
```

## Two requests at once

A mechanic with nothing to do asks for the next job:

<!-- snippet: workshop-mechanics.sw#next -->
```stitchwort
--| Gives a mechanic the job that has waited longest: 404 if none waits.
def takenNext (mechanic: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  let take := [Sql.to .mechanic (Some mechanic), Sql.to .taken (Some (Clock.now ()))]
  Sql.transaction (busy := Http.busy) (() =>
    match (waiting.limit 1).fetch with
      | [] => Http.refuse Status.notFound "nothing_waiting" "no job is waiting"
      | [job, .._] =>
        match (Jobs.table.set take .id (Sql.is job.id)).save with
          | Ok _ => Http.ok job.bike
          | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number")
```

Why the transaction? Take it off, and the program still compiles. But say that only the trike is waiting, and two mechanics ask at the same moment, of two copies of the service. Both requests read that it is waiting, both write, and both are answered with the trike. The job belongs to whoever wrote last, and the other mechanic doesn't know. With the transaction, one gets the job and the other a 404.

An ordinary test doesn't show this, since on the model one request is answered at a time. But `stitchwort check` warns, `L-SPLIT-TRANSACTION`: "`takenNext` changes the database because of what it read there, and somebody else may change it in between". It looks through helper functions too. For a handler that only another namespace runs, the warning is where it is run with no transaction round it. It doesn't see every such write, and `stitchwort explain L-SPLIT-TRANSACTION` lists what it misses.

Some such writes are right, because a constraint refuses the bad ones, say. Then `@[allow "split-transaction"] -- why` above the handler silences it.

A test can play the two requests at once:

<!-- snippet: workshop-mechanics.sw#at-once -->
```stitchwort
--| What the service does for one request, all of them coming at `nextMorning`.
def served (request: Request): () → {Sql Shop} Nat := () =>
  Clock.fixed nextMorning (() => (Http.answer respond request).status.code)

test "two mechanics ask for the one waiting job at once: one gets it" :=
  let asks := [Http.Test.postText "/mechanics/1/next" "", Http.Test.postText "/mechanics/2/next" ""]
  (Sql.everyOrder served shop asks).all (after => (after.answered.map .answer).sort == [200, 404])
```

`Sql.everyOrder serve start requests` plays the requests on the model in the orders in which their reads, writes and transactions can fall between one another. It gives a list, with everything those orders can come to: `after.now` is the shop, and `after.answered` the requests with their answers. Without the transaction this test fails.

Keep to two or three short requests, since the orders can be many: two requests of five writes each have 252.

No more than 12 statements and transactions are played in all, unless you give `pieces`. All are answered `Kept`. If the order of rows matters, give `(ways := [Kept, Reversed])`: each request is then answered both ways, in every combination.

## Something that runs out

A theatre holds a seat for ten minutes while somebody pays. A hold that has run out is free again. It is easy to sell a seat twice here, even with a transaction round everything. The small program [examples/theatre.sw](examples/theatre.sw), with one evening and two seats, has the mistake and the way round it:

<!-- snippet: theatre.sw#tables -->
```stitchwort
--| A seat set aside until a moment, or sold: then `until` is `None`.
@[sql]
type Hold = { id: Nat, until: Option Instant }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id

--| How many seats there are.
def seats: Nat := 2

--| Holds a seat for ten minutes.
def hold (now: Instant): Sql.Add Theatre :=
  Holds.table.add (id => { id, until = Some (now.plus (Duration.ofMinutes 10)) })

--| Saves the hold, and answers its number.
def held (now: Instant): {Sql Theatre, Fail, Throw ApiError} Response := match (hold now).save with
  | Ok id => Http.created [codec := Json.digits] id
  | Err _ => Http.refuse Status.conflict "not_held" "the seat could not be held"
```

The obvious way asks what the time is, and compares:

<!-- snippet: theatre.sw#trap -->
```stitchwort
--| Sold, or still held at `now`.
def takenAt (now: Instant): Sql.Condition Hold := (Sql.isNull.on .until).or ((Sql.moreThan (Some now)).on .until)

--| WRONG: a hold that has run out for this request may not have for another.
def bookedByClock (): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    if (Holds.table.all |> .whereThat (takenAt now)).total Sql.count |> .fetch ≥ seats then
      Http.refuse Status.conflict "full" "no seat is free"
    held now)

--| WRONG, for the same reason: pays for a hold that hasn't run out.
def paidByClock (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let running := ((Sql.is id).on .id).and ((Sql.moreThan (Some (Clock.now ()))).on .until)
  match (Holds.table.setExistingThat [Sql.to .until None] running).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.notFound "no_hold" "that hold has run out"
```

**What goes wrong.** Each request reads the clock before it uses the database, and may then wait. So times don't come in the order of the transactions: a request that changes the database later can carry an earlier time. Two copies of the service whose clocks differ do the same. Say one seat is sold, and the other is held until ten o'clock:

1. Ada's payment reads the clock: a second to ten. Then it waits.
2. Bob's booking reads the clock: a second past ten. Ada's hold has run out, so Bob is given a seat.
3. Ada's payment goes on. By its own clock the hold is still running, so it is accepted.

Three seats of two are gone. No transaction prevents this: each request did the right thing, but for a time of its own.

A load test may well not show this. On one machine, 400 rounds aimed at the moment a hold ends sold no seat twice. With a few milliseconds' wait after reading the clock, 27 of 400 did. The design below had none in either test.

**What to do instead.** Let the database say whether a hold is over, and not the clock. A hold is over when its row is gone:

<!-- snippet: theatre.sw#kept -->
```stitchwort
--| Gives up the holds that have run out.
def release (now: Instant): Sql.Write Theatre := Holds.table.delete .until (Sql.atMost (Some now))

--| Every hold there is: sold, running, or run out and not yet given up.
def holds: Sql.One Theatre Nat := Holds.table.all.total Sql.count

def booked (): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    match (release now).save with
      | Err _ => Http.refuse Status.conflict "not_released" "the old holds could not be given up"
      | Ok _ =>
        if holds.fetch ≥ seats then Http.refuse Status.conflict "full" "no seat is free"
        held now)

--| Makes a hold a sale. It reads no clock: a hold that is there can be paid.
def pay (id: Nat): Sql.Write Theatre := Holds.table.setExisting [Sql.to .until None] .id (Sql.is id)

def paid (id: Nat): {Sql Theatre, Fail, Throw ApiError} Response := match (pay id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.notFound "no_hold" "that hold was given up"
```

A booking first deletes the holds that have run out, and then counts every hold that is left. Only a booking looks at the clock, and only to choose which holds to delete. A payment needs its hold to be there, and doesn't ask the time. So in step 3 above Ada's hold is gone, and she is told so. If her payment is first, her row is a sale, and Bob's booking doesn't delete it. Somebody who pays late gets the seat if nobody has taken it, which is what they would want.

To test this, give each request a clock of its own. `Sql.outcomeAt now` runs a handler with the clock stopped at `now`, and gives a refusal or a failure as a value. `Sql.everyOrder` takes requests of any type, so here one is a pair of a time and what is asked:

<!-- snippet: theatre.sw#tests -->
```stitchwort
type Ask = | Book | Pay (id: Nat)

def byClock: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response
  | Book => bookedByClock ()
  | Pay id => paidByClock id

def answer: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response
  | Book => booked ()
  | Pay id => paid id

def ten: Instant := Instant.at (Date.of 2026 12 24) 10 0 0
def before: Instant := ten.minus (Duration.ofSeconds 1)
def after: Instant := ten.plus (Duration.ofSeconds 1)

--| One seat is sold, and the other held until ten o'clock.
def evening: Theatre := { holds = [{ id = 1, until = None }, { id = 2, until = Some ten }] }

--| A booking that read the clock just after ten and a payment that read it
--| just before, in every order the two can fall in: the most seats then
--| sold or held.
def most (service: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response): Option Nat :=
  Sql.everyOrder ((now, ask) => Sql.outcomeAt now (() => service ask)) evening [(after, Book), (before, Pay 2)]
    |> .map (mixture => (mixture.now.holds.filter (takenAt after).holds).length)
    |> .maximum

test "by the clock, two seats are sold three times" := most byClock == Some 3

test "with the holds given up first, two seats are two in every order" := most answer == Some 2
```

With many shows in the table, a booking deletes and counts the holds of its own show only. The same goes for anything set aside for a while, such as a table in a restaurant or stock in a basket. In [chapter 15](15-a-rule-about-every-request.md#where-something-runs-out) the rule is proved for every request, whatever its clock says.

## Signing in

So far anybody may ask for anything. The small program [examples/signing-in.sw](examples/signing-in.sw) gives each owner a *token*: a long random text, which the owner sends with every request and which nobody can guess. An owner's jobs are then for that owner alone.

<!-- snippet: signing-in.sw#records -->
```stitchwort
--| Somebody whose bicycles are here. `tokenHash` is the SHA-256 of the token
--| they sign in with; the token itself is kept nowhere.
@[sql]
type Owner = { id: Nat, name: Text, tokenHash: Text }

--| A bicycle left for repair. `owner` is an owner's number.
@[sql]
type Job = { id: Nat, bike: Text, owner: Nat }

type Shop = { owners: List Owner, jobs: List Job }
```

**Making a token.** The owner gets it once, in the answer to signing up:

<!-- snippet: signing-in.sw#sign-up -->
```stitchwort
@[json]
type NewOwner = { name: Text }

@[json]
type SignedUp = { token: Text }

def newToken (): {Entropy, Fail} Text := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")

def newOwner (name tokenHash: Text): Sql.Add Shop := Owners.table.add (id => { id, name, tokenHash })

--| Takes an owner on. The answer is the only time the token is shown.
def signUp (new: NewOwner): {Entropy, Sql Shop, Fail} Response :=
  let token := newToken ()
  match (newOwner new.name (Crypto.sha256Hex token)).save with
    | Ok _ => Http.created ({ token }: SignedUp)
    | Err _ => Fail.fail "the owner could not be added"
```

`Entropy.bytes 32` is 32 bytes from the system's own source of randomness, and `Crypto.hex` writes them as 64 letters and digits. (`Random` is for games and tests: its numbers follow from a seed.) `main` already has `Entropy.system` round the service, for the database.

The table keeps only `Crypto.sha256Hex token`. Whoever reads the table, or a copy of it, can't sign in with what is there: the way back from the hash is to guess the token, and there are too many. SHA-256 is fast, and here that does no harm.

**A password is different.** People choose passwords that can be guessed, and a fast hash lets a thief try billions of guesses at a stolen table. If you can, keep no passwords. If you must, `Crypto.pbkdf2HmacSha256 password.utf8 salt 600000` is slow on purpose: 600,000 rounds is what [OWASP](https://cheatsheetseries.owasp.org/cheatsheets/Password_Storage_Cheat_Sheet.html) asks of it at least, and took 48 ms here, during which the service answers nobody else. The `salt` is `Entropy.bytes 16`, new for each password and kept beside the key. Compare the keys with `Crypto.sameBytes`.

**Who is asking.** The token comes in a header, `authorization: Bearer TOKEN`:

<!-- snippet: signing-in.sw#signed-in -->
```stitchwort
def ownerBy (token: Secret): Sql.Query Shop Owner :=
  Owners.table.all |> .whereIs .tokenHash (Crypto.sha256Hex token.reveal)

--| Answers with `handler`, given the owner whose token the request carries,
--| or refuses with a 401. Looking the token up and what `handler` does are
--| one transaction.
def signedIn (request: Request) (handler: Owner → {Sql Shop, Fail, Throw ApiError} Response):
    {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    let owner := request.bearer.flatMap (token => (ownerBy token).first.fetch)
    handler (owner.orThrow request.notSignedIn))
```

`request.bearer` is the token in the header, or `None` if there isn't exactly one. It is a `Secret` ([chapter 6](06-namespaces-and-library.md)), so it can't be printed by mistake, and `reveal` is the way to its text. It says what was sent, not that it is good: the look-up says that. A search for the hash needs no `Crypto.sameBytes`, since how long it takes says something about the hash and nothing about the token.

`request.notSignedIn` is the refusal, a 401. A 401 must say in a header, `www-authenticate`, how to sign in, and this one does. It is an ordinary `ApiError`: for words of your own, `{ request.notSignedIn | message = "…" }`.

**A user name and a password.** An older client, or a browser with no page to sign in on, sends both with every request, by HTTP Basic. `request.basic` reads them, as two `Secret`s, and `Http.notSignedInBasic` is the refusal, at which a browser asks its user for them. This service has one user, whose password comes from its environment:

<!-- snippet: basic-sign-in.sw#staff -->
```stitchwort
def respond (password: Secret) (request: Request): {Throw ApiError, Fail} Response :=
  let staff := (answer: () → {Throw ApiError, Fail} Response) =>
    if request.basic.any (.is (Secret.of "staff") password) then answer ()
    else Throw.throw (Http.notSignedInBasic (realm := "reports"))
  let routes := [
    Route.fixed Get (Path.from "health") (() => Http.ok "up"),
    Route.fixed Get (Path.from "reports") (() => staff (() => Http.ok "12 bikes mended"))
  ]
  let description := Route.fixed Get (Path.from "openapi.json") (() =>
    Http.ok (Http.OpenApi.document "Reports" "1" routes |> Http.OpenApi.securedBy "staff" Basic ["GET /reports"]))
  Http.Routes.respond [..routes, description] request

def main(): {IO, Fail, Partial} () :=
  let password := (Env.real (() => Secret.fromEnv "STAFF_PASSWORD")).orFail "STAFF_PASSWORD isn't set"
  Http.serveWith (respond password)
```

`.is` compares both parts with `Secret.same`, so how long a wrong guess takes doesn't say how much of it was right. For many users, look `login.user.reveal` up in a table and compare the slow hash of `login.password.reveal` instead. `Client.signedInBasic` is the calling side, and `Http.Request.basicReadsWithBasic` proves that `request.basic` reads whatever it signs:

<!-- snippet: basic-sign-in.sw#tests -->
```stitchwort
test "the reports are for who has the password" :=
  let at := Origin.of "https://reports.example.com"
  let reports := (password: Text) =>
    Client.answeredBy (Http.answer (respond (Secret.of "tandem"))) (() =>
      Client.signedInBasic at (Secret.of "staff") (password := Secret.of password) (() =>
        Client.callFixed Get at (Path.from "reports") Text))
  reports "tandem" == Ok "12 bikes mended"
    ∧ match reports "trike" with
      | Err (Refused response _) =>
        response.headers.get "www-authenticate" == Some "Basic realm=\"reports\", charset=\"UTF-8\""
      | _ => False
```

**Which routes are open.** Each route of the shop's says so itself:

<!-- snippet: signing-in.sw#routes -->
```stitchwort
def Paths.job: Path Nat := Path.from "jobs" |> .hole (Hole.nat "id")

def respond (request: Request): {Entropy, Sql Shop, Fail, Throw ApiError} Response :=
  let routes := [
    Route.fixed Get (Path.from "health") (() => Http.ok "up"),
    Route.on Post (Path.from "owners" |> .body NewOwner) signUp,
    Route.on Post (Path.from "jobs" |> .body NewJob) (new => signedIn request (booked new)),
    Route.on Get Paths.job (id => signedIn request (shown id))
  ]
  let description := Route.fixed Get (Path.from "openapi.json") (() =>
    Http.ok
      (Http.OpenApi.document "Workshop" "1" routes
        |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs", "GET /jobs/{id}"]))
  Http.Routes.respond [..routes, description] request
```

The last lines describe the service to other tools; more of them [below](#saying-which-routes-need-a-token). Of the four routes the first two are open. The others hand `signedIn` a handler that takes the owner last, so `booked new` and `shown id` are still waiting for one. A handler that takes an owner can't be listed without one: that doesn't compile.

<!-- snippet: signing-in.sw#handlers -->
```stitchwort
@[json]
type NewJob = { bike: Text }

def booked (new: NewJob) (owner: Owner): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Jobs.table.add (id => { id, bike = new.bike, owner = owner.id })).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err _ => Http.refuse Status.conflict "not_booked" "the job could not be booked"

--| One of the owner's jobs. Another owner's is a 404, as one that isn't there is.
def shown (id: Nat) (owner: Owner): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Jobs.table.all |> .whereIs .id id |> .whereIs .owner owner.id).first.fetch with
    | Some job => Http.ok job.bike
    | None => Http.refuse Status.notFound "no_such_job" "no job of yours has that number"
```

A path and a body are read before the handler runs. So a stranger who sends a bad body gets a 400, not a 401.

**Why the look-up is in the transaction.** What a request may do rests on who sent it, and that can change: a token is withdrawn, a person leaves. If `signedIn` looked the token up and then ran the handler outside the transaction, that could happen in between, in another copy of the service. A handler that only writes would never notice, and `check` warns of it with `L-SPLIT-TRANSACTION`. In here it can't happen. A transaction inside a handler joins this one. A transaction can't read the clock, so a handler that needs the time takes it as an argument, read before `signedIn` is called.

**404 or 403?** Bob asks for Ada's job, and `shown` answers 404, as for a job that isn't there. A 403 would tell him that there is a job of that number. Use a 403 where the caller may know of the thing and only may not do this to it: a member of a team who can read its list but not change it.

<!-- snippet: signing-in.sw#tests -->
```stitchwort
def shop: Shop := {
  owners = [
    { id = 1, name = "ada", tokenHash = Crypto.sha256Hex "adas-token" },
    { id = 2, name = "bob", tokenHash = Crypto.sha256Hex "bobs-token" }
  ],
  jobs = [{ id = 1, bike = "tandem", owner = 1 }]
}

--| The answers to `requests` in turn, and the shop afterwards.
def served (requests: List Request): (Shop, List Response) :=
  Sql.onModel shop Kept (() => Entropy.predictable 0 (() => requests.map (Http.answer respond)))

def carrying (token: Text) (request: Request): {Fail} Request :=
  Http.Test.withHeader request "authorization" "Bearer ${token}"

test "ada sees her job; to bob it isn't there; no token and a wrong one are a 401" :=
  let ask := Http.Test.get "/jobs/1"
  let answers := (served [carrying "adas-token" ask, carrying "bobs-token" ask, ask, carrying "eves-token" ask]).snd
  answers.map .status.code == [200, 404, 401, 401]
    ∧ answers.map (.headers.get "www-authenticate")
      == [None, None, Some "Bearer realm=\"service\"", Some "Bearer realm=\"service\", error=\"invalid_token\""]

test "the token from signing up signs in, and only its hash is kept" :=
  let (after, signedUp) := served [Http.Test.post "/owners" ({ name = "cy" }: NewOwner)]
  let token := ((signedUp.head.flatMap (answer => (answer.json SignedUp).toOption)).orFail "no token").token
  let book := carrying token (Http.Test.post "/jobs" ({ bike = "trike" }: NewJob))
  (Sql.onModel after Kept (() => Entropy.none (() => (Http.answer respond book).status.code))).snd == 201
    ∧ (after.owners.map .tokenHash).contains (Crypto.sha256Hex token)
    ∧ !(after.owners.map .tokenHash).contains token
```

`Entropy.predictable 0` stands in for the system in the tests, with bytes that count up, and `Entropy.none` for a system that gives none. A printed request shows `authorization: ***`, so a failed test or a log line doesn't give a token away.

To withdraw a token, give its row the hash of a new one. For several tokens each, or tokens that run out, make a table of tokens that refers to the owners. The connection isn't encrypted, and a token can be read on the way, so put a proxy that speaks TLS in front of the service.

### Saying which routes need a token

[Chapter 12](12-write-a-service.md#describing-the-service-to-other-tools) makes a description of a service from its routes. The routes here don't know which of them need a token: only their handlers do. So `respond` says it, in the description it answers `GET /openapi.json` with:

<!-- snippet: signing-in.sw#described -->
```stitchwort
  let description := Route.fixed Get (Path.from "openapi.json") (() =>
    Http.ok
      (Http.OpenApi.document "Workshop" "1" routes
        |> Http.OpenApi.securedBy "token" Bearer ["POST /jobs", "GET /jobs/{id}"]))
  Http.Routes.respond [..routes, description] request
```

`Http.OpenApi.securedBy` takes a name for the way of signing in, the way itself (`Bearer`, `Basic`, or `ApiKey "x-api-key"` for a key in a header of its own), and the operations that need it. The document then has the scheme, and each of these operations refers to it and lists a 401:

```json
"securitySchemes": { "token": { "type": "http", "scheme": "bearer" } }

"security": [ { "token": [] } ]
```

`GET /jobs/{id}` stands for the `HEAD` beside it too. An operation the document hasn't, `POST /jbos`, doesn't compile, and the message says `the document has no operation POST /jbos`.

But nothing compares the list with the handlers: leave `signedIn` out of a route, and the description still says that it needs a token. A test does that. It asks for each operation without a token, and those that answer 401 must be those the description says need one:

<!-- snippet: signing-in.sw#described-test -->
```stitchwort
test "without a token, the operations the description says need one answer 401, and no others" :=
  let described := (served [Http.Test.get "/openapi.json"]).snd.head
  let description := (described.flatMap (answer => (answer.json Json).toOption)).orFail "no description"
  let asks := [
    ("GET /health", Http.Test.get "/health"),
    ("HEAD /health", Http.Test.request Head "/health" Bytes.empty),
    ("POST /owners", Http.Test.post "/owners" ({ name = "cy" }: NewOwner)),
    ("POST /jobs", Http.Test.post "/jobs" ({ bike = "trike" }: NewJob)),
    ("GET /jobs/{id}", Http.Test.get "/jobs/1"),
    ("HEAD /jobs/{id}", Http.Test.request Head "/jobs/1" Bytes.empty)
  ]
  let refused := asks.filter (ask => (served [ask.snd]).snd.map .status.code == [401])
  asks.map .fst == Http.OpenApi.operations description ∧ refused.map .fst == Http.OpenApi.secured description
```

The test compares the operations it asks for with the description's too, so a new route fails it until the route is in `asks`, and then until the description is right about it.

## SQL text

The pipes cover selects of one table, joins of two, groups and totals. For a join of three tables, say, or a window function, write the SQL:

<!-- snippet: workshop.sw#text -->
```stitchwort
type Latest = { owner: Text, bike: Text }

--| Each owner's most recent jobs, as many as asked for. A query built
--| with pipes can't number the rows of each group; a window function
--| does, so this one is written as SQL and read against the schema when
--| the file is checked.
def latestText: Sql.Checked Schema.current Nat Latest := {
  written = Sql.written "with ranked as (select owner, bike, row_number() over (partition by owner order by id desc) as place from jobs) select owner, bike from ranked where place <= $1"
    (Sql.Shape.of (owner bike => { owner, bike }) |> .column "owner" .owner |> .column "bike" .bike),
  fits = byDecision
}

--| What the text means, in the author's words: the model answers with
--| this. Nothing checks it against the text.
def latest: Sql.Meant Schema.current Shop Nat Latest := latestText.meaning (places way shop =>
  (way.arrange shop.jobs).filter (job =>
    (shop.jobs.filter (other => other.owner == job.owner && job.id < other.id)).length < places)
    |> .map (job => { owner = job.owner, bike = job.bike }))

def newest: {Sql Shop, Fail} Response :=
  Http.ok ((latest.fetch 1).sortOn .owner |> .map (job => "${job.owner}: ${job.bike}"))
```

`Sql.written` takes the text and the shape of a row of its answer: the function that builds the row, then for each column its name in the answer and the row's field. The types beside `Schema.current` are the parameter's, here a `Nat`, and the row's. `fits = byDecision` reads the text against the schema when the file is checked: that it parses, that its tables and columns exist, that `$1` is used as the kind of value given, and that the answer's columns are the shape's by name and kind. A misspelt column is a compile error.

**What can be read.** Only this, and anything else is an error that says where:

- `select` of columns, `count(*)`, `min(c)` and `max(c)`, each with `as` if you like;
- `distinct`, and `distinct on (…)`;
- the window functions `row_number()`, `rank()`, `dense_rank()`, `count(*)`, `min(c)` and `max(c)`, with `over (partition by … order by …)`;
- `from`, `join` and `left join … on`, of any number of tables;
- `where`: a column compared with a column or a parameter, `is null`, `is not null`, `and`, `or`, `not` and brackets;
- `group by` any number of columns, `union` and `union all`;
- `order by`, with `asc`, `desc`, `nulls first` and `nulls last`, and `limit $n`;
- `for update`, `for update skip locked`, and `with name as (…)`.

So there is no value in the text, not even `'UTC'` or `10`: each is a parameter. There is no cast, no arithmetic, no `sum` or other function, no subquery, no `having`, and no write. Groups, totals and the difference of two columns are for the pipes: `groupBy`, `groupByAll`, `having`, `firstOfEach`, `plus` and `minus`. What neither can say, fetch the rows and work out.

**What is lost.** On a database the text is what runs. The model can't run SQL, so `meaning` gives it a function to answer with instead: what you say the text means. Nothing compares the two. A wrong join in the text passes every test, so try the text on a database. Without a `meaning` the fetch fails on the model, and says which text has none.

## When it is in use

**What is compared at the start.** The tables in `Tables.all` are compared with `Schema.current`, and on every connection `Schema.current` is compared with the database's own catalogue. A missing table or column, a column of another type, a different key or foreign key: each is a *stop*, and the service fails with the list before it listens:

```
error: the database is not what the schema says:
stop: the database has none of this program's tables: run the migrations on it, then start again (the command is `apply HOST PORT USER DATABASE MIGRATIONS`, given to the program that calls `Sql.Migrate.command`)
```

That is an empty database. Where only some of the migrations have run, the list names each file that has not. A partitioned table is compared as a plain one, and its partitions are not extra tables.

Differences that can't change what a statement means are *notes*, which `notes := noted` prints: an extra table, say, or an extra column that may be null. A table of the schema that isn't in `Tables.all` is a note too, and so, in one line, are the checks.

Some things a database can do have no place in the model, and are stops too: a trigger, say, or a table that inherits from one of the program's, since every read would give its rows too. Under each stop's first line stand the reason and what you can do. The top of the library's `Sql/Verify.sw` lists them all (`stitchwort std-source Sql/Verify.sw`).

If you know that one does no harm, accept it. The report ends with the argument to paste into `Sql.overPostgres`, such as `(accepted := ["bookings: the trigger bookings_touch"])`, with those you accepted before. If it is about a narrower column, give `Sql.Migrate.command` the same argument, or `schema --check` goes on failing.

The model still doesn't know of what you accepted: a write that an exclusion constraint refuses is a 500. For a better answer, read what is in the way first, in the same transaction.

**When two requests collide.** Inside a transaction you can write as if no other request were running. PostgreSQL keeps that promise (each is *serializable*, the strictest level) by stopping a transaction when another one has changed what it read. `overPostgres` then runs the body again from its beginning, 10 times in all at most unless you give `tries`. That is safe, because the body can only ask the database, refuse or fail.

The next run sees what the other request did. So if that request took the name you wanted, you get `Taken`, and not a 500. From the third conflict on it first waits a few milliseconds, 78 at most in all, and this copy of the service answers nobody else meanwhile. A refusal that may not be a conflict, or a lost connection, is tried three times at most.

If every try collides, nothing is saved, and `busy` says what the caller gets. With `(busy := Http.busy)` it is a 503, code `busy`, that says to ask again. The reason is in the service's log only: `503 POST /jobs/1/finish: busy: the transaction was tried 10 times …`, and the line ends "nothing of it was saved (`Sql.overPostgres` takes `(tries := n)` for more)". Without `busy` it is a 500. For other words write `(busy := why => { Http.busy why | message = "…" })`.

`busy` is only for collisions. When the database can't be reached, or refuses a statement, the answer is still a 500, since asking again may not help.

**A lost connection.** The next request connects again. The request that lost it depends on whether anything of it may have been saved. A read can't have been, nor a transaction whose `COMMIT` had not been sent, so those are sent again by themselves. A write outside a transaction may have been, and so may a `COMMIT` whose answer was lost. Those are a `Fail`, which says that nobody knows.

**A long write and a clean stop.** Asked to stop, the server gives the request in hand 8 seconds. So `overPostgres` lets one statement take 5, unless you give it `(statementWithin := …)`. PostgreSQL ends a longer one with nothing of it saved, and the request is a 500 whose line in the log names the limit. Time spent waiting for a row that another connection holds counts.

A lower `statement_timeout` that the user or the database has stays, and migrations have that one too: `set local statement_timeout = 0` at the start of a file lifts it.

A `COMMIT` has no limit. One that a stop cuts off may have been saved, though the client got no answer.

**An old copy beside a new migration.** When an old copy of the service next connects, or is started again, it looks at what the migration changed. It goes on beside what its statements don't meet: a new table, a new column that may be null or has a default, a new index that isn't unique. `0002_mechanics.sql` is such a migration. `noted` prints `the database is ahead of this program: 0002_mechanics.sql has been run on it, and this program goes on beside what it changed`, then a line for each difference.

It also goes on beside a new check, a new table that refers to one of its own, a generated column or a column of a domain. But a write or a delete that those refuse is a 500, and a line at the start says so. If a column's check now takes one more word, the old copy can't read a row that has it: a list with one such row in it is a 500. A line says that too.

Beside anything else it stops: a column dropped, renamed or of another type, a column that must be given, a new unique column, a table that inherits from one of its own.

Two things can't be seen from the tables, and then the old copies must be stopped first:

- *What a migration did to the rows.* It may change what a value means, pounds to pence say.
- *A new rule.* What you proved of the old copy is about the old copy, which doesn't know the new rule and goes on breaking it: [chapter 15](15-a-rule-about-every-request.md#one-version-of-the-program) has an example. Where there is a table or a column that it doesn't know, a line at its start names it as a reminder.

## Changing a column of a service that can't stop

If the service may stop for a minute, stop it, run the migration and start the new one. This section is for when it may not: for a while old and new copies run side by side, on one database.

The example gives the customers' `name` another name, `legal`. No single migration can do it, since the old copies need the old column until the last of them has gone. It takes four releases. Before each new one starts, every copy older than the one before it has stopped, so at most two versions run at once:

| Release | Migration to run before it | It reads | It writes |
|---|---|---|---|
| 0, the old one | | `name` | `name` |
| 1 | add `legal`, with a default | `name` | both |
| 2 | fill `legal`; give `name` a default | `legal` | both |
| 3 | none | `legal` | `legal`; `name` is left over |
| 4 | drop `name` | `legal` | `legal` |

**Release 1** starts after [0002_legal.sql](examples/renaming/migrations/0002_legal.sql):

<!-- snippet: renaming/migrations/0002_legal.sql -->
```sql
-- Beside programs that don't know the column, which leave it out.
alter table customers add column legal text not null default '';
```

The default is for release 0. It leaves the new column out of its inserts, and without a default each of them would fail. (Started again, it would refuse to run.) Release 1 writes both columns, and reads the old one: a customer that release 0 has added or renamed is right in `name` only.

**Release 2** starts once release 0 has gone, and the next migration has run:

<!-- snippet: renaming/migrations/0003_filled.sql -->
```sql
-- Once every program that runs writes both columns. From now on `name` may
-- be left out: '' is a text, which the programs that still read it can read.
update customers set legal = name where legal <> name;
alter table customers alter column name set default '';
```

From here on `legal` is right in every row, since every program that runs writes it. So release 2 reads it. It still writes `name`, for release 1 beside it. The program is [examples/renaming-both.sw](examples/renaming-both.sw), and these are the lines about the two columns:

<!-- snippet: renaming-both.sw#columns -->
```stitchwort
--| What the customer is called.
def Customer.called (customer: Customer): Text := customer.legal

def add (called: Text): Sql.Add Shop := Customers.table.add (id => { id, name = called, legal = called })

def rename (id: Nat) (called: Text): Sql.Write Shop :=
  Customers.table.setExisting [Sql.to .name called, Sql.to .legal called] .id (Sql.is id)
```

In release 1 `called` is `customer.name`, and nothing else differs but the schema.

**Release 3** has no `name` in its record any more ([examples/renaming.sw](examples/renaming.sw)). The database still has it, for release 2, and `tablesFit` would say so: a column of the schema is missing here. `.withLeftOver` says that it is meant, with the type that the older release has for the column:

<!-- snippet: renaming.sw#tables -->
```stitchwort
--| `name` is still in the database, for the release before this one.
def Tables.all: List Sql.Described := [Customers.table.described |> .withLeftOver "name" Text]

theorem tablesFit: Schema.current.faults Tables.all = [] := byDecision
```

`tablesFit` then holds only if both releases can work:

- the new one can add a row without the column: it has a default, or may be null;
- the old one can read what is there: the column has the type you gave, and may be null only if that is an `Option`;
- the column is there. A misspelt name is an error, and so is one that has been dropped.

So a migration that lets `name` be null, in place of the default, fails the check with `customers.name is left over, and may be null in the schema`. Release 2 would answer each list of customers with a 500. Whether it can make sense of the default is for you to judge: here `''` does no harm, as release 2 doesn't read `name`.

**Release 4** starts once release 2 has gone, after the last migration:

<!-- snippet: renaming/migrations/0004_no_name.sql -->
```sql
-- Once every program that runs leaves `name` over.
alter table customers drop column name;
alter table customers alter column legal drop default;
```

Release 3 goes on beside it, because it said that the column is left over. A copy of release 2 would refuse to start. Release 4 is release 3 without the `.withLeftOver`, which is an error now that the schema has no such column.

**Other changes** are parts of this one:

- *To remove a column* takes releases 3 and 4, and before them a migration that gives it a default.
- *To add one that must have a value* takes releases 1 and 2. This holds too for a column worked out from others, such as what is left to pay of an invoice. Suppose a migration adds it, fills it and makes it `not null` with no default. The old copies can't add an invoice from that moment, and the payments they take leave the new column wrong. With a default they go on, and nothing may trust the column until they have gone and it has been filled again.
- *Another type* for a column is a new column, and so a change of name.
- *A column with a foreign key, or in the table's key*, can't be left over, since the program's model would be wrong about deletes. Nor can one in a unique constraint, unless it may be null and has no default. For those the service has to stop.

An [SQL text](#sql-text) that names a column that is left over would fail once the column is dropped. `Schema.current` still has the column, so check the texts against the schema without it:

`def Schema.used: Sql.Schema := Schema.current.asUsedBy Tables.all`

A text that is a `Sql.Checked Schema.used Nat Latest`, and its meaning a `Sql.Meant Schema.used Shop Nat Latest`, then stops the build if it names one: `the column name is left over: a migration will drop it, and this statement would then fail`. With no column left over, `Schema.used` has the same tables and columns as `Schema.current`, so a service that has texts can use it from the start.

## What isn't there

- A column holds text, whole numbers, truth values, moments (`timestamptz`, an `Instant`) or days (`date`, a `Date`), of the years 1 to 9999 and in UTC. There are no decimals, no `uuid`, no `json`, and no `timestamp` without a zone. `schema` leaves a column of another type, or one that the database generates, out of the schema file and says so, and the service can't use it. If such a column must be given and has no default, the service refuses to start.
- No count of the rows an update or a delete changed, only whether there were any (`setExisting`, `deleteExisting`). For the number, ask for `.total Sql.count` first, in the same transaction.
- One connection, and one request at a time, as in chapters 12 and 13. To answer more at once, run more copies.
- An add makes one number, and answers nothing else. Two rows that each need one are two adds in one `Sql.transaction`.

The workshop runs. [Chapter 15](15-a-rule-about-every-request.md) proves that no request, whatever it is and whatever comes at the same moment, leaves a finished job without its charge. [Chapter 16](16-somebody-elses-api.md) adds a call to somebody else's API, for which no transaction can answer.
