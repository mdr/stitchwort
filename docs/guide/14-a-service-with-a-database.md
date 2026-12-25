# 14. A service with a database

The desk of [chapter 13](13-a-service-that-remembers.md) keeps what it knows in a file and rewrites the whole file on every change. This chapter's service keeps it in PostgreSQL. It is a bicycle workshop: a bicycle is booked in as a job, a finished job is charged for, and an owner can ask what they have in.

You need to know SQL, and nothing of the library, `Std.Sql`. The idea of the library is this:

- A table is described once, as a value. Queries and writes are values too, built from it with pipes.
- The database has a *model*: an ordinary record holding a list of rows for each table. Every query and write means something on the model, so tests run with no database.
- The service's handlers perform the ability `Sql`. A test handles it with the model; `main` handles it with a connection to PostgreSQL. The handlers are the same code both times.

The whole program is [examples/workshop.sw](examples/workshop.sw). `POST /jobs` books a bicycle in, `POST /jobs/2/finish` finishes a job and charges for it, `GET /owners/ada/jobs` lists an owner's jobs, and `GET /takings` is everything charged so far. Then the workshop grows, with a second migration, a join and a total for each group: that part is [examples/workshop-mechanics.sw](examples/workshop-mechanics.sw). The last part of the chapter proves a rule about every request. A service works without it, and you can stop before it.

## Records, and the model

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

## Tables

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

Columns can also be written by hand: `Sql.table .charges (key := .job) [columns := Sql.Shape.of (job pence => { job, pence }) |> .with .job |> .with .pence |> .columns]`. The compiler checks that a row built again from its own columns is the same row, so two swapped columns are an error that names them.

The pipes after it add what only some tables have: `.withMade .id` says the database numbers this column itself (`generated always as identity`; a row of such a table is added with `table.add`, below), and `.withUnique` adds a unique column ([used below](#a-column-that-may-be-null-and-a-unique-one)).

A foreign key is a `Sql.Link`. Both tables take part in it: the one that holds the column says `.refersBy`, and the one referred to says `.referredToBy`. The link is a value of its own, and names the model's fields and not the tables, because each table is defined with it. With the link on both, the model refuses what the database would: a charge for a job that isn't there, and deleting a job that has a charge. The two columns must hold the same kind of thing. A pipe left out, or two different links, is found by the two theorems of the next part.

## The schema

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

theorem jobsFit: Jobs.table.faults Schema.current = [] := byDecision
theorem chargesFit: Charges.table.faults Schema.current = [] := byDecision

--| The service's tables, for `main` to give to `Sql.overPostgres`, which
--| compares them with the schema once more when the service starts.
def Tables.all: List Sql.Described := [Jobs.table.described, Charges.table.described]
```

`Schema.current` is the database's tables as they should be, as plain data. You don't write it: a tool writes it from the migrations ([below](#the-same-program-on-postgresql)).

`Jobs.table.faults Schema.current` lists where a table's description and the schema disagree, and the two theorems say that the list is empty. `byDecision` works it out when the file is checked. Rename a column in the schema and the theorem fails, with the list as its message. Write one for each table. Nothing asks for them, so the tables are also put in a list, `Tables.all`, and the service compares that list with the schema again when it starts. That list can't be forgotten: `Sql.overPostgres` doesn't check without its `(tables := …)`.

## Queries and writes

<!-- snippet: workshop.sw#queries -->
```stitchwort
def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id

--| An owner's jobs, the oldest first.
def jobsOf (owner: Text): Sql.Ordered Shop Job Job := Jobs.table.all |> .whereIs .owner owner |> .orderBy .id

--| Everything charged so far, in pence.
def takings: Sql.One Shop Int := Charges.table.all.total (Sql.the .pence).sumOrZero
```

`Jobs.table.all` is every row, and each pipe narrows or orders it. `.whereIs .owner owner` is `where owner = $1`. A value is never spliced into the SQL: it travels beside the text.

`.orderBy (.id)` takes a number, a truth value, a moment or a day. Text has no order until you name one: `.ordered (Sql.byCodePoint (.owner)).ascending`, and `(Sql.byCodePoint (.owner)).atLeast "m"` to compare. It puts capitals before small letters.

The types say what kind of answer comes back. A `Sql.Query` is rows in no order. Once ordered it is a `Sql.Ordered`. A total of everything is a `Sql.One`, a single value: `sumOrZero` is `coalesce(sum(pence), 0)`, an `Int`, where plain `sum` would be an `Option Int`, because SQL's sum of no rows is null.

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

One `.where` after another is `and`. For `or`, put each test on its field and give the whole to `.whereThat`: `.whereThat (((Sql.is "ada").on .owner).or ((Sql.is True).on .done))`.

`.orderBy .id` orders by a number or a moment. Text has to say which order it means. `byCodePoint` is the only one there is, and it puts capitals before small letters. `.limit` comes after an order.

`.whereNone others link` keeps the rows that no row of `others` goes with: it is `where not exists`. `.whereAny others link` keeps the rows that some row of `others` goes with, each once: `where exists`. Which rows go together is the link's to say. `Shop.chargeOf.fromTarget` goes from a job to its charges, and `Shop.chargeOf.toTarget` from a charge to its job. `others` is a query too, so it can have a `.where` of its own.

<!-- snippet: workshop.sw#writes -->
```stitchwort
--| Takes a bicycle in. The database gives the job its number.
def book (bike owner: Text): Sql.Add Shop := Jobs.table.add (id => { id, bike, owner, done = False })

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to .done True] .id (Sql.is id) |> .then (Charges.table.insert { job = id, pence })
```

A `Sql.Write` is one or more statements saved together or not at all: `.then` joins two. `set` is an `update`: the list says which columns get which values, and the field and test after it say which rows, as they do for `where`. `table.delete .id (Sql.is id)` is written the same way. One that matches no row is saved all the same, having changed nothing, as in SQL. When there must be a row, write `setExisting` or `deleteExisting`, which are refused if there is none ([used below](#a-column-that-may-be-null-and-a-unique-one)).

`book` is a `Sql.Add`, not a `Sql.Write`, because it answers something: the number the database gave the new job. `add` takes the row as a function of that number.

## Testing on the model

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

`query.run shop` is the rows, `write.apply shop` is the shop afterwards or the `Sql.Clash` that refused it, and `.statement.text` is the SQL. The model keeps the constraints the tables declare: finishing a job twice is `Taken "charges"`, since a job has one charge.

The last test is about a number nobody chooses. PostgreSQL promises only that a made number is new; it leaves gaps. So `add.run gap shop` is one outcome a database may give, and a different `gap` gives a different number. The test runs it with two gaps, and checks only what no database can change.

## Handlers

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

`.first.fetch` is one row or `None`, for a query that finds one row at most. `.any.fetch` is a `Bool`: whether there is a row. Ordered, `.first` is the first in that order: end the order with the key, or two jobs opened at the same moment leave the database to choose. Going down, a job with no date comes first; leave those out with `.where (.opened) Sql.notNull`.

**When a write is refused.** `save` answers `Ok`, or `Err` with a `Sql.Clash`. It is a value because the service should decide what to tell the caller. These are all of them:

| Clash | Why | Answered to |
|---|---|---|
| `Taken table` | a row there has that key, or that value in a unique column | an insert, an add, a change |
| `Missing table column target` | the column refers to a row of `target` that isn't there | an insert, an add, a change |
| `CantHold table column` | the database can't hold the value, such as a number too big for a `bigint` | an insert, an add, a change |
| `StillUsed table by column` | the table `by` still refers to the row | a delete, or a change of the key |
| `NoSuchRow table` | no row matched | `setExisting`, `deleteExisting`, `changeExisting` |
| `IsMade table column` | the write gives a number that the database makes: use `add` | an insert, a change |
| `NotMade table` | the table has no `.withMade`: use `insert` | an add |

The last two are mistakes in the program. Import the ones you match on: `import Std.Sql.Clash (Taken)`. A `check` constraint is not among them. The model doesn't know it, and a write that breaks one is a 500 that saves nothing. So a handler tests such a thing itself, and answers a 422. An insert is `Taken` only when a row does share a key that the table declares; one that PostgreSQL refuses by any other rule is a 500 too, and the log names the table's constraints.

Anything else that goes wrong with a database is a `Fail`. Let it end the request: the server answers 500, and the caller may ask again.

**A transaction.** `finished` reads, decides and writes, and another request's write must not come between. `Sql.transaction` makes its body one transaction. A handler that reads and then writes does both inside one. `stitchwort check` warns of one that doesn't, `L-SPLIT-TRANSACTION`; [Two requests at once](#two-requests-at-once) shows what goes wrong then, and a test for it. The body of a transaction can ask the database, refuse and fail, and nothing else. Read the clock before it, and see [Something that runs out](#something-that-runs-out) before you compare that time with one in the database. `(busy := Http.busy)` is the answer when other transactions were in the way each time it was tried, a 503 that asks the caller to try again ([A conflict](#the-same-program-on-postgresql) says when).

The job's number is answered with `[codec := Json.digits]`: a JSON number with every digit written. A `Nat` has no JSON codec unless one is named, because a program that reads JSON numbers as floats rounds a whole number past 2^53 without saying so. `SafeNat` is the type that stays below that, and a database's `bigint` needn't.

## Routes, and the service on the model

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

These are chapter 8's routes. The one thing to notice is `respond`'s row: `Sql Shop` is still in it. Something outside must handle it, and a test does so with the model:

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

`way` says which of the answers a database may give the model gives: the order of the rows of a query with no `order by`, and the numbers the adds make. `Kept` and `Reversed` are two ways, each with an order and numbers of its own. A test that passes only one way leans on luck, so run the tests that read rows both ways, as the takings test does. To choose the numbers, write the way as a record: with `{ reversed = False, numbers = [7, 3] }` the first add makes 7 and the second 3. `orders` does it for the rows, a list of places for each read: `{ Kept | orders = [[1]] }` puts the first read's second row first, which neither `Kept` nor `Reversed` does of three.

**A number in the address.** `Http.Test.post` takes its address as written in the test. It doesn't take one with a value in it, `"/jobs/${id}/finish"`, because nothing shows when the file is checked that this is an address. For that there is `Http.Test.to`. It takes the route's path and what its holes hold, in the order in which the handler gets them:

<!-- snippet: workshop.sw#addressed -->
```stitchwort
--| The request to finish the job of this number.
def finishing (id: Nat): {Fail} Request :=
  Http.Test.to Post (Paths.job |> .at "finish" |> .body Bill) (id, { pence = 4000 })

test "each unfinished job can be finished" := (served Kept ([1, 2, 3].map finishing)).snd.map .fst == [409, 200, 200]
```

It performs `Fail`, since a text put in a path might make no address. A test may do that, and a helper like `finishing` says so in its type.

## The same program on PostgreSQL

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
          Http.serveWith (port := settings.port) (request => respond request))))))
```

`Sql.overPostgres settings schema (tables := …) body` handles `Sql` with a connection. It needs the real network, the clock and randomness (for the sign-in), so it stands outside the server: `Http.serveWith` takes a function from a request, where `Http.serve` takes a list of routes, and it is the one to use when the handlers perform an ability handled round the server.

**Settings and the password.** `Postgres.Settings.fromEnv "WORKSHOP_DB"` reads `WORKSHOP_DB_HOST` (127.0.0.1 if it isn't set), `WORKSHOP_DB_PORT` (5432), `WORKSHOP_DB_USER` (which must be set), `WORKSHOP_DB_NAME` (the user's name) and `WORKSHOP_DB_PASSWORD`. A missing user, or a port that isn't one, is a `Fail` that names the variable. The password is a `Secret` ([chapter 13](13-a-service-that-remembers.md)), which no message shows. It signs in by SCRAM-SHA-256, which never sends it. The connection itself is not encrypted: there is no TLS yet, so the database should be on the same machine or a private network.

**What is compared at the start.** The tables in `Tables.all` are compared with `Schema.current`, and on every connection `Schema.current` is compared with the database's own catalogue. A missing table or column, a column of another type, a different key or foreign key: each is a *stop*, and the service fails with the list before it listens:

```
error: the database is not what the schema says:
stop: the database has none of this program's tables: run the migrations on it, then start again (the command is `apply HOST PORT USER DATABASE MIGRATIONS`, given to the program that calls `Sql.Migrate.command`)
```

That is this chapter's service on an empty database. Where only some of the migrations have run, the list names each file that has not. Differences that can't change what a statement means, such as an extra table or an extra column that may be null, are *notes*, which `notes := noted` prints. A table of the schema that isn't in `Tables.all` is a note too, and so, in one line, are the checks.

Some things a database can do have no place in the model, and are stops too: a trigger, say, an exclusion constraint, or a table that inherits from one of the program's, whose rows every read would give too. Under each stop's first line stand the reason and what you can do. If you know that one does no harm, accept it: the report ends with the argument to paste into `Sql.overPostgres`, such as `(accepted := ["bookings: the trigger bookings_touch"])`, with those you accepted before. The model still doesn't know of it: a write that an exclusion constraint refuses is a 500. To answer it, keep the rule in the program too: a transaction that reads what is in the way before it writes.

**Migrations.** The tables are made by numbered SQL files; this service has one, [examples/workshop/migrations/0001_workshop.sql](examples/workshop/migrations/0001_workshop.sql), two `create table` statements. They are run by a program of their own, [examples/workshop-migrate.sw](examples/workshop-migrate.sw), so that it can run when the service no longer compiles against the old tables:

<!-- snippet: workshop-migrate.sw@main -->
```stitchwort
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why
```

It has two commands. `apply` runs the files not yet run on the real database, each in a transaction, and records each with a hash of its text. When a file fails, `apply` names it and the statement, shows what PostgreSQL said, and stops, and nothing of that file is kept. `schema` runs all the files on a scratch database and writes `Schema.current` from what they made. In a project it writes a file of its own, which the service imports, `import Workshop.Schema (Schema)` for the namespace `Workshop.Schema`; here it is pasted into the one file. Nothing applies migrations when the service starts.

**A conflict.** Every transaction is serializable, the strictest level, so its body can be read as if it ran alone. The price is that PostgreSQL may refuse one whose reads another transaction has made stale. `overPostgres` then runs the body again from its beginning, 3 times at most unless you give `tries`. If another request takes the value between your transaction's read and its update, that is one such case: the second run sees it, and you get `Taken`, not a 500. Running again is safe because the body can do nothing but ask the database, refuse and fail. When the tries are used up nothing of the body is saved, and the transaction throws the refusal that `busy` makes of the reason: with `(busy := Http.busy)` the caller gets a 503, code `busy`, that says to ask again, and the reason is in the service's log only (`503 POST /jobs/1/finish: busy: the transaction was tried 3 times …`). `Http.busy` is an ordinary function, so for other words write your own, `(busy := why => { Http.busy why | message = "…" })`. Without `busy` it is a `Fail`, a 500. Everything else that stops a transaction is a `Fail` with `busy` too, for asking again may not help: a database that can't be reached, a statement refused, a connection lost on the last try.

**A lost connection.** The operation that met it is a `Fail`, and the next one connects again. A read, or a transaction whose `COMMIT` had not been sent, is sent again by itself. A `COMMIT` whose answer was lost is not, since it may have been saved; the failure says that nobody knows.

## Running it

This needs a PostgreSQL with a database `workshop` and a user `workshop`. If you have PostgreSQL's programs and no server running, these lines make one to try things on, in a folder `pgdata`. It asks for no password and listens only on this machine:

```sh
$ initdb -D pgdata -A trust -U workshop
$ pg_ctl start -w -D pgdata -l pgdata/server.log -o "-c listen_addresses=127.0.0.1 -c port=5432 -c unix_socket_directories="
$ createdb -h 127.0.0.1 -U workshop workshop
```

`pg_ctl stop -D pgdata` stops it, and deleting the folder removes it. Then, in the folder [examples](examples/):

```sh
$ stitchwort run workshop-migrate.sw -- apply 127.0.0.1 5432 workshop workshop workshop/migrations
0001_workshop.sql: run and recorded, in one transaction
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

**A long write and a clean stop.** Asked to stop, the server gives the request in hand 8 seconds, but it waits up to 30 for a statement's answer (`replyWithin`), so a stop during a long write becomes a kill; PostgreSQL still finishes the statement, and then rolls a transaction back but keeps a write made outside one. So give the service's user a shorter limit in the database, `alter role workshop set statement_timeout = '5s'`: a statement that reaches it is ended there with nothing saved, the request is a 500 and the stop is clean. The limit is for each statement, from the next connection on, and migrations run by the same user have it too (`set local statement_timeout = 0` at the start of a file lifts it); a shorter `replyWithin` is no substitute, since a transaction that hears nothing is sent again, up to three times in all.

## A second migration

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

1. Write the schema again from both files. `schema` takes the server's address and port, a user, the folder of migrations and the file to write:

   ```sh
   $ stitchwort run workshop-migrate.sw -- schema 127.0.0.1 5432 workshop workshop-mechanics/migrations Schema.sw
   wrote Schema.sw: 3 tables
   ```

   It names no database because it makes an empty one, runs every file on it, reads the tables back and drops it. So the user must be allowed to create databases, and the workshop's own data isn't touched. In a project, add the file's namespace as a last argument: `… src/Workshop/Schema.sw Workshop.Schema`. With `-` in the file's place the schema is printed instead, alone on standard output.
2. Check the program, and fix what no longer fits. `jobsFit` fails and names the columns `jobs.mechanic` and `jobs.taken`; once `Job` has the fields, so does each place that builds a `Job`. A new table needs its own `faults` theorem and a place in `Tables.all`.
3. Run the tests: they need no database.
4. Stop the old service and run the new file on the real database. `apply` skips the first file, which it has recorded:

   ```sh
   $ stitchwort run workshop-migrate.sw -- apply 127.0.0.1 5432 workshop workshop workshop-mechanics/migrations
   0002_mechanics.sql: run and recorded, in one transaction
   ```

5. Start the new service.

Started before step 4, the new service stops and says that `0002_mechanics.sql` has not been run.

**An old copy beside a new migration.** Step 4 can also come first, with the old service still running. It goes on, when it next connects or is started again, beside a migration that only adds what its statements don't meet: a table, a column that may be null or has a default, an index that isn't unique. `0002_mechanics.sql` is one, and `noted` prints `the database is ahead of this program: 0002_mechanics.sql has been run on it, and this program goes on beside what it changed`, then a line for each difference. Beside a new check, a new table that refers to one of its own, a generated column or a column of a domain it goes on too, but a write or a delete those refuse is a 500, and a line at the start says so. Beside anything else it stops: a column dropped, renamed or of another type, a column that must be given, a new unique column, a table that inherits from one of its own. What a migration did to the rows can't be seen, so when one changes what a value means, pounds to pence say, stop the old copies first.

For a build script there is `schema --check`, with the same arguments after it. It writes nothing, and fails if the schema file isn't what the migrations give, which is how a forgotten step 1 is found.

## A column that may be null, and a unique one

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

A column that may be null is an `Option`: `mechanic: Option Nat` is `None` until somebody takes the job on. A column that is `not null` is the plain type. A type of your own over one of these is a column with one line, as `type JobId = new Nat` is with `instance JobId.stored: Sql.Stored JobId := Sql.Stored.through .value JobId (id => byComputing)`: what is written is the number inside, and the last argument is the proof that reading it back gives the same `JobId`. If the two sides disagree, the `faults` theorem says so. `taken` is a moment, an `Instant` ([std](../../crates/elab/src/std/Instant/Instant.sw)), in a `timestamptz` column: always UTC, to the microsecond. A day with no time is a `Date`, in a `date` column.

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
```

`Sql.isNull` finds the nulls. To compare with a value, give an `Option`: `.whereIs .mechanic (Some 2)`. A null passes neither a test nor its `.not`, as in SQL. `Sql.dayOf` is the day a moment is on, by UTC's midnights and not the database's time zone. For a day somewhere else, ask from its first moment up to the next day's: `.where .taken (Sql.atLeast (Some midnight)) |> .where .taken (Sql.lessThan (Some nextMidnight))`.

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

A name that somebody has is `Taken "mechanics"`, and `hired` answers it with a 409. There is no need to look for the name first. The database decides, so two requests with one name can't both be saved. `Taken` also stands for a primary key that is taken; it names the table and not the column.

`given` doesn't read first either. An update that matches no row answers `Ok`, so with a plain `set` a job that isn't there would be a 204. `setExisting` is refused with `NoSuchRow` then, and that is the 404. `deleteExisting` and `changeExisting` are the same for `delete` and `change`.

The time is the service's `Clock.now ()` and not SQL's `now()`, so a test sets it, with `Clock.fixed`. `Http.noContent` is a 204, an answer with no body.

The test runs the service on the model, as before (`statuses` is `served` with only the status codes kept):

<!-- snippet: workshop-mechanics.sw#statuses -->
```stitchwort
test "a name that is taken is a 409, whichever way the database answers" :=
  let hire := Http.Test.post "/mechanics" ({ name = "kit" }: Hire)
  statuses Kept [hire, hire] == [201, 409] ∧ statuses Reversed [hire, hire] == [201, 409]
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

Take `Sql.transaction` off, and the program still compiles. But two mechanics can now ask at the same moment. Say that only the trike is waiting. Both requests read that it is, both write, and both are answered with the trike. The job belongs to whoever wrote last, and the other mechanic doesn't know. On a real database, with two copies of the service and one waiting job, that happened in 60 rounds of 60. With the transaction, one mechanic got the job in every round and the other a 404.

An ordinary test doesn't show this, since on the model one request is answered at a time. `stitchwort check` warns, `L-SPLIT-TRANSACTION`: "`takenNext` changes the database because of what it read there, and somebody else may change it in between". It looks through helper functions too. Some such writes are right, because a constraint refuses the bad ones, say; then `@[allow "split-transaction"] -- why` above the handler silences it. It doesn't see every one, and `stitchwort explain L-SPLIT-TRANSACTION` lists what it misses.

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

`Sql.everyOrder serve start requests` plays the requests on the model in the orders in which their reads, writes and transactions can fall between one another. It gives a list, with everything those orders can come to (two reads next to one another come to the same either way round, so they are played once): `after.now` is the shop, and `after.answered` the requests with their answers. Without the transaction this test fails. Keep to two or three short requests, since the orders can be many: two requests of five writes each have 252. No more than 12 statements and transactions are played in all, unless you give `pieces`. All are answered one `way`, `Kept`, so give `(way := Reversed)` in a second test if the order of rows matters.

## Something that runs out

A theatre holds a seat for ten minutes while somebody pays. A hold that has run out is free again. It is easy to write this so that a seat is sold twice, even with a transaction round everything. The small program [examples/theatre.sw](examples/theatre.sw) has the mistake and the way round it. It has one evening, two seats, and one table:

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

Three seats of two are gone. No transaction prevents this. Each request did the right thing for the time it had, and they had different times.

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

To test this, give each request a clock of its own. `Sql.outcomeAt now` stops the clock at `now`, and `Sql.everyOrder` takes requests of any type, so here one is a pair of a time and what is asked:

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

With many shows in the table, a booking deletes and counts the holds of its own show only. The same goes for anything set aside for a while, such as a table in a restaurant or stock in a basket. [Later](#a-rule-about-every-request) the rule is proved for every request, whatever its clock says.

## A join, and a total for each group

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

A row of the join is a `Sql.Joined Job Mechanic`, so a column needs its side: `Sql.ofLeft .bike` is the job's, `Sql.ofRight .name` the mechanic's. The field of the pair does as well: `Sql.ascending (.left.id)` is `(Sql.ofLeft .id).ascending`. A left join's right side may be missing, so there it is `Sql.ifAny`. `.select` picks the columns to answer. It takes a `Sql.Choice`, which is written like a table's shape: the function that builds the answer, then one `.with` for each value. Without a `select` the answer is the pairs, with `.left` and `.right`.

A job with no mechanic is in no row of this join, as in SQL. `leftJoin` keeps it, with `None` on the right, and `Sql.ifAny .name` is then the name as an `Option`.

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

`.having (Sql.atLeast 2)` after `groupBy` keeps the groups whose total passes a test. For more than groups and a total of each, fetch the rows and count them in the handler, or write the SQL, if the next part's list allows it.

These queries run on the model like any other:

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

test "mechanics with nothing to do, and those who have had an owner's job" :=
  let reopened := (Jobs.table.set [Sql.to .done False] .id (Sql.is 2)).leaves shop
  free.run reopened |> .map .name == ["sam"]
    ∧ (knownTo "ada").run shop |> .map .name == ["mo", "sam"]
    ∧ (knownTo "bob").run shop |> .map .name == ["sam"]

test "each owner's total; cy, with no charge, has no group" :=
  spent.run shop == [{ key = "ada", total = 6500 }, { key = "bob", total = 900 }]
```

A group exists only if some row is in it: `cy` has paid nothing, and is not in the list with a 0.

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

## SQL text, for what a query can't say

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

`Sql.written` takes the text and the shape of a row of its answer. `fits = byDecision` reads the text against the schema when the file is checked: that it parses, that its tables and columns exist, that `$1` is used as the kind of value given, and that the answer's columns are the shape's by name and kind. A misspelt column is a compile error.

**What can be read.** Only this, and anything else is an error that says where:

- `select` of columns, `count(*)`, `min(c)` and `max(c)`, each with `as` if you like, and `distinct`;
- the window functions `row_number()`, `rank()`, `dense_rank()`, `count(*)`, `min(c)` and `max(c)`, with `over (partition by … order by …)`;
- `from`, `join` and `left join … on`, of any number of tables;
- `where`: a column compared with a column or a parameter, `is null`, `is not null`, `and`, `or`, `not` and brackets;
- `group by` any number of columns, `union`, `order by`, `limit $n`, `for update`, and `with name as (…)`.

So there is no value in the text, not even `'UTC'` or `10`: each is a parameter. There is no cast, no arithmetic, no `sum` or other function, no subquery, no `having`, and no write. Groups and totals are for the pipes: `groupBy`, `groupByAll` and `having`. What neither can say, fetch the rows and work out.

**What is lost.** On a database the text is what runs. The model can't run SQL, so `meaning` gives it a function to answer with instead: what you say the text means. Nothing compares the two. A wrong join in the text passes every test, so try the text on a database. Without a `meaning` the fetch fails on the model, and says which text has none.

## A rule about every request

Tests try some requests. A theorem can speak of all of them. This part needs [chapter 10](10-proofs.md).

The workshop has a rule its database can't hold as a constraint, because it is about two tables: every finished job has its charge.

<!-- snippet: workshop.sw#rule -->
```stitchwort
--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id
```

It is a statement about a `Shop`. The claim is that if it holds before a request it holds after, whatever the request is, and whatever other requests do meanwhile. The proof has a theorem for each step, from the inside out:

1. one for each write: it keeps the rule;
2. one for each handler that writes, which is the handler's own cases with step 1 in them;
3. one for the service, with a line for each route;
4. one for any number of requests at once, a line long.

Keep to this. With a theorem for each handler, a mistake is shown in seconds and at the handler it is in. In one big proof the check can go on for minutes before it says anything. `stitchwort check --only finishedAnswers workshop.sw` checks one of them (in a project, give the theorem's full name and no file).

**The writes.**

<!-- snippet: workshop.sw#writes-keep -->
```stitchwort
--| Finishing keeps the rule: the job it marks is the one it charges for.
theorem finishCharged ∀ (shop after: Shop) (id pence: Nat) (before: shop.Charged)
    (done: (finish id pence).apply shop = Ok after):
    after.Charged :=
  (rewrite (finish id pence).savedIs shop after done then
    (j member wasDone =>
      match List.memMapIf _ _ _ j member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound .id id old isIt).flipped)
        | (old, wasThere, Inr (_, same)) =>
          match before old wasThere (rewrite <- same then wasDone) with
            | (c, cMember, cIsIts) => (c, Inr cMember, rewrite same then cIsIts)))

--| Booking keeps the rule, whichever number the database gives: the new
--| job isn't done.
theorem bookCharged ∀ (shop after: Shop) (bike owner: Text) (id: Nat)
    (before: shop.Charged) (done: (book bike owner).Allows shop (Ok (id, after))):
    after.Charged :=
  (rewrite (book bike owner).savedIs shop id after done then
    (j member wasDone =>
      match member with
        | Inl isNew => Void.impossible (Bool.falseNotTrue (rewrite <- isNew at wasDone then wasDone))
        | Inr old => before j old wasDone))
```

Both begin the same way. A write carries `does`, the model it leaves when it is saved, and the law `savedIs` says so (for an add, given the number): after that one rewrite the goal is about the tables as the write changed them, and the table the write didn't touch is as it was by computing. What is left is the rule's own argument. For `finish`, a job in the changed table either is the one just marked, whose charge was just inserted, or is an old one, unchanged, whose charge is still there (`List.memMapIf` splits a member of a conditionally changed list that way). For `book`, the hypothesis is `Allows`: every outcome a database may give, the job saved under any number no job had. The new job isn't done, and nothing leans on which number it got.

The rule says only what you write in it. If a proof needs what a `check` constraint says, make it part of the rule. The same goes for the key, that no two jobs have one number, but that one is ready made. Make the rule a record with a field `keyed: Jobs.table.Keyed shop` beside its own. Give such a record to `Sql.keeps` as `(shop => Sound shop)`, `Sound` being its name: a type's name on its own isn't a function, as `Shop.Charged`, a `def`, is. After each write one line proves it again, `Sql.Table.setKeyed (.id) (Sql.is id) done` for a `set` and `Sql.Table.addKeyed done` for an `add`, whatever number the database made, and `Sql.Table.sameRow` says that two jobs with one number are one job ([sql-keeps-loop.sw](../../examples/accept/sql-keeps-loop.sw)). What a foreign key says you can have without asking. A table's law `deleteIntact` says that after a saved delete no row points at a removed one, `setIntact` and `changeIntact` say it of the other writes, and `Sql.Link.intactFinds` then gives the row pointed at. For `setExisting` there is `setExistingSaved`: one that was saved is a `set` that was saved.

**The handlers.**

<!-- snippet: workshop.sw#handlers-keep -->
```stitchwort
--| Booking a job keeps the rule, with other requests using the database too.
theorem bookedKeeps ∀ (shop: Shop) (way: Sql.Way) (booking: Booking) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => booked booking)) :=
  match ran: (book booking.bike booking.owner).onModel way shop with
    | Ok (id, after) =>
      bookCharged shop after booking.bike booking.owner id before (Sql.Add.onModelSaved _ way shop after id ran)
    | Err clash => before

--| And so does finishing one.
theorem finishedKeeps ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (bill: Bill) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => finished id bill)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (jobById id).first.means way shop with
          | None => before
          | Some job =>
            match saved: (finish id bill.pence.toNat).apply shop with
              | Ok after => finishCharged shop after id bill.pence.toNat before saved
              | Err clash => before
```

`Sql.keeps Shop.Charged shop way body` says that `body`, begun in `shop`, keeps the rule while others use the database too. `Sql.outcome` turns a refusal and a failure of the handler into values, so that what is left uses only the database: it is `Fail.toResult (() => Throw.toResult …)` of it and no more. For a handler that reads the clock, write `Sql.outcomeAt now (() => …)`, which stops the clock at `now`.

Each proof follows its handler. `booked` splits on what the add was answered, and `Sql.Add.onModelSaved` turns a saved one into what `bookCharged` asks. `finished` opens the transaction, which is the two lines with `Sql.Closed.aroundIs`, then splits on the row found and on the write. (In a transaction with two reads, the second is answered `way.asked`, since a database may give its rows in another order: `match other: (jobById id).first.means way.asked shop with`. With two adds, the second is answered `way.next`: [sql-keeps-numbers.sw](../../examples/accept/sql-keeps-numbers.sw).) Where nothing was written the shop is as it was, which is `before`. A handler that answers one clash differently, as `hired` does, needs an arm for each here too: `Err (Taken _) => before`, then `Err _ => before`.

**What a read found.** Often the proof must know what row the handler has: that it is in the table, and has the number asked for. Prove that in a theorem of its own, and use the theorem in the handler's proof:

<!-- snippet: workshop.sw#found -->
```stitchwort
--| The job that `jobById` finds is one of the shop's, and has that number.
theorem jobFound ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (job: Job)
    (found: (jobById id).first.means way shop = Some job):
    job ∈ shop.jobs ∧ job.id = id :=
  let (there, isIt) :=
    Jobs.table.all.whereSound ((Sql.is id).on .id) shop job (Sql.Query.firstFrom (jobById id) way shop job found)
  (there, Sql.isSound .id id job isIt)
```

This matters when a query is wrong. In a table with two columns of numbers, a query can compare the wrong one and still have the right type. A theorem like this one then fails within seconds, and shows a small database for which it is false. With the same lines inside the handler's proof, the check can take minutes, and the message has no example.

**A rule kept by looking first.** Many rules of this kind are kept by a handler that asks whether anything is in the way, and writes if the answer is no. Say that no bicycle may have two jobs waiting:

<!-- snippet: workshop.sw#look-first -->
```stitchwort
--| The jobs of a bicycle that aren't done.
def waitingFor (bike: Text): Sql.Query Shop Job := Jobs.table.all |> .whereIs .bike bike |> .whereIs .done False

--| Books a bicycle in, unless it is in already.
def bookedOnce (booking: Booking): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if (waitingFor booking.bike).any.fetch then Http.refuse Status.conflict "already_in" "that bicycle is here already"
    booked booking)

--| No bicycle has two jobs waiting.
def Shop.Once (shop: Shop): Prop := ∀ (a b ∈ shop.jobs) => a.done = False → b.done = False → a.bike = b.bike → a = b
```

The proof needs what the answer no says of the table, and `notAny` gives it: no row passes all the tests of the query. It takes the answer, that the job is in the table, and a proof for each `.where`, in order, with `()` to end them. Together they are impossible.

<!-- snippet: workshop.sw#look-first-keeps -->
```stitchwort
--| Booking keeps the rule when the query found no job waiting.
theorem bookOnce ∀ (shop after: Shop) (bike owner: Text) (id: Nat) (before: shop.Once)
    (none: (waitingFor bike).any.value shop = False) (done: (book bike owner).Allows shop (Ok (id, after))):
    after.Once :=
  let free: ∀ (job ∈ shop.jobs) => job.done = False → job.bike ≠ bike := job member open same =>
    (waitingFor bike).notAny none member (Sql.isFinds .bike job same, Sql.isFinds .done job open, ())
  rewrite (book bike owner).savedIs shop id after done then
    (a inA b inB openA openB same =>
      match inA, inB with
        | Inl isA, Inl isB => rewrite <- isA, <- isB
        | Inl isNew, Inr old => Void.impossible (free b old openB (rewrite <- isNew at same then same.flipped))
        | Inr old, Inl isNew => Void.impossible (free a old openA (rewrite <- isNew at same then same))
        | Inr oldA, Inr oldB => before a oldA b oldB openA openB same)

theorem bookedOnceKeeps ∀ (shop: Shop) (way: Sql.Way) (booking: Booking) (before: shop.Once):
    Sql.keeps Shop.Once shop way (Sql.outcome (() => bookedOnce booking)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match none: (waitingFor booking.bike).any.value shop with
          | True => before
          | False =>
            match ran: (book booking.bike booking.owner).onModel way shop with
              | Ok (id, after) =>
                bookOnce shop after booking.bike booking.owner id before none
                  (Sql.Add.onModelSaved _ way shop after id ran)
              | Err clash => before
```

`Sql.isFinds` is the proof for a `.whereIs`, and `Sql.isNullFinds` for a `Sql.isNull`. For a comparison, rewrite with its law, such as `Sql.atMostHoldsNat` or `Sql.atMostHoldsDate`: [sql-none-found.sw](../../examples/accept/sql-none-found.sw) does it for days that may not overlap. With one proof missing the error lists the tests. A handler that fetched the rows, or the first of them, has `fetchNone` and `firstNone`, and gives what they say to `noneFound`.

**A rule about a sum.** The workshop hires a coach now and then, and sells seats on it: no coach may have more seats booked than it has. The handler asks the database for the sum. The rule is about the model, so it adds up a list, with a function that says what one row counts for:

<!-- snippet: ../../../examples/accept/sql-keeps-total.sw@seatsTaken,seatsOn,Roomy,takenIs -->
```stitchwort
def seatsTaken (coach: Nat): Sql.One Depot Int :=
  Bookings.table.all |> .whereIs .coach coach |> .total (Sql.the .seats).sumOrZero

def seatsOn (coach: Nat) (booking: Booking): Nat := if booking.coach == coach then booking.seats else 0

type Roomy (depot: Depot): Prop = {
  room: ∀ (coach ∈ depot.coaches) => depot.bookings.sumBy (seatsOn coach.id) ≤ coach.seats,
  keyed: Coaches.table.Keyed depot
}

theorem takenIs ∀ (coach: Nat) (depot: Depot):
    (seatsTaken coach).value depot = (depot.bookings.sumBy (seatsOn coach)).toInt :=
  Bookings.table.all.sumWhereIs .coach coach .seats depot
```

Write the function so that it gives 0 for the rows of another coach, rather than filtering them out first. `sumWhereIs` then says that the database's sum and the list's are one number. For a count there is `countWhereIs`, where a row counts 1 or 0, and for another condition than `.whereIs` there are `sumWhere` and `countWhere`.

What a write does to such a sum is a law too, and `arithmetic` does the rest:

<!-- snippet: ../../../examples/accept/sql-keeps-total.sw@bookRoomy,cancelRoomy -->
```stitchwort
theorem bookRoomy ∀ (depot after: Depot) (coach: Coach) (number seats id: Nat)
    (before: Roomy depot)
    (there: coach ∈ depot.coaches)
    (its: coach.id = number)
    (free: depot.bookings.sumBy (seatsOn number) + seats ≤ coach.seats)
    (done: (book number seats).Allows depot (Ok (id, after))):
    Roomy after :=
  let coaches: after.coaches = depot.coaches := rewrite (book number seats).savedIs depot id after done
  {
    room = each listed =>
      let member: each ∈ depot.coaches := rewrite <- coaches then listed
      let added := Bookings.table.addSum (seatsOn each.id) done
      match same: number == each.id with
        | True =>
          let isIt: coach = each :=
            Coaches.table.sameRow .id before.keyed there member arithmetic byComputing byComputing
          rewrite <- its, isIt at free then arithmetic
        | False => arithmetic [before.room each member],
    keyed = rewrite (book number seats).savedIs depot id after done then before.keyed
  }

theorem cancelRoomy ∀ (depot after: Depot) (id: Nat)
    (before: Roomy depot)
    (done: (cancel id).apply depot = Ok after):
    Roomy after :=
  let coaches: after.coaches = depot.coaches := rewrite (cancel id).savedIs depot after done
  {
    room = each member =>
      arithmetic [
        Bookings.table.deleteSumLe .id (Sql.is id) (seatsOn each.id) done,
        before.room each (rewrite <- coaches then member)
      ],
    keyed = rewrite (cancel id).savedIs depot after done then before.keyed
  }
```

`addSum` says that an add puts the new row's part on the sum, and `deleteSumLe` that a delete makes no sum larger, whichever rows go. To know the sum exactly there are `deleteSum`, for a row deleted by its key, `setSum` and `changeSum`, for one changed by its key, and `deleteThatSum`. `setSumSame` is for a `set` of something that isn't counted. Each takes `done`, that the write was saved. The rest of the file is the handler and its proof, where `takenIs` turns the handler's own test into `free`.

**A rule about everything a handler can do.** Open the transaction first, as above. Then name with `let` each thing the handler decides: what its reads found (`let out := (openOf book).any.value library`) and what its write gave (`let saving := (Loans.table.insert lent).apply library`). State what a saved write means as one lemma about the whole library, with `saving = Ok after` as a premise. Then `cases known, member, out, saving then byFacts [thatLemma]` makes one case for each way the handler can end. In each case, what the case says is a fact `byFacts` can use, so the lemma applies where the write was saved. Name every deciding value: `cases` then splits nothing else, and that keeps it quick. To see a case that stays open, write `?` in place of `byFacts`.

**With no transaction** round a read and a write there is a *gap* between them. Others may change the shop there, so the proof has to go on from any shop that keeps the rule, and not from the one that was read. Where the write rests on what was read, that often can't be done, and that is how the mistake is found: [sql-keeps-race.sw](../../examples/accept/sql-keeps-race.sw) has a handler that keeps its rule only with its transaction. Where it can, the proof gives a pair at the gap: that the rule holds there, and what happens from any later shop. [sql-keeps.sw](../../examples/accept/sql-keeps.sw) has such a proof, with a call to another service in the gap.

**A handler that only reads** keeps every rule. Where it is short, `before` alone is the proof, as in the service below: the handler is computed, and the shop left is the one it began with. A handler with a transaction, or with much that depends on what it read, isn't computed so easily. For it there is `Sql.OnlyReads`, which says that every step is a read. Its proof is one line, and the line says nothing of what is read or how the handler branches. This one is a theatre's, which lists a day's shows and the seats free for each:

<!-- snippet: ../../../examples/accept/sql-only-reads.sw@listed,listedReads,listedKeeps -->
```stitchwort
def listed (day: Option Date): {Clock, Sql Theatre, Fail, Throw ApiError} List (Text, Int) :=
  let Some day := day else Http.refuse Status.badRequest "no_day" "say which day, as day=2026-12-24"
  let now := Clock.now ()
  let (shows, held) := Sql.transaction (() => ((showsOn day).fetch, (heldAt now).fetch))
  shows.map (show =>
    let taken := (held.find (.key == show.id)).map .total |> .getOr 0
    (show.title, show.seats.toInt - taken))

theorem listedReads ∀ (day: Option Date): Sql.OnlyReadsWithClock (() => listed day) := rule =>
  cases then Sql.StepsWithClock.transactionThen cases (found => cases)

theorem listedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (day: Option Date)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => listed day)) :=
  (listedReads day).keeps before
```

`cases` follows the handler past its reads and into each branch, as far as the transaction. The second `cases` does the same inside the transaction, and the last with what comes after, whatever was `found`. Where the transaction is the last thing the handler does, the line is `rule => cases then Sql.StepsWithClock.transaction cases`, and with no transaction it is `rule => cases`. For a handler that doesn't read the clock, leave `WithClock` out of all the names. Then `(listedReads day).keeps before` is the proof for any rule, a record or not. (A handler that doesn't read the clock, in a service where others do, has `.withClock.keeps before`.) If a `rewrite` with `Sql.Closed.aroundIs` ends in `E-REWRITE-BUDGET` in a handler like this, this is the way round it. Keep `listedReads` a theorem of its own: with the rule in hand, `cases` would take the rule apart too. [sql-only-reads.sw](../../examples/accept/sql-only-reads.sw) has a handler of each kind, and one with two transactions.

**With a loop** `before` is not enough, since nobody knows how many queries there will be. `Sql.Steps` says that each operation by itself keeps the rule, as every read does, and its laws take a loop at one go:

<!-- snippet: ../../../examples/accept/sql-keeps-loop.sw@listing,listingKeeps -->
```stitchwort
def listing: {Sql Shop, Fail, Throw Text} List Text :=
  Sql.transaction (() => Jobs.table.all.fetch.flatMap (job => (partsOf job.id).fetch.map .name))

theorem listingKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (Sql.outcome (() => listing)) :=
  Sql.Steps.keeps (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (job now way kept => byComputing))) before
```

The function is about one turn: each read is given a shop that keeps the rule and goes on, and `byComputing` is the end. `flatMapThen` takes a second function, for what the handler does after the loop; `map` and `forEach` have the same two. A loop that writes is proved like this too, if each write keeps the rule in any shop that does. For a handler that reads the clock, write `Sql.StepsWithClock`.

**The service.**

<!-- snippet: workshop.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, every finished job still has its
--| charge, with other requests using the database too. Proof idea: the
--| law of whole services (`Http.Routes.everyRespond`) asks one proof for
--| each route; a route that only reads leaves the shop as it was, and the
--| two that write have the two theorems above.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps Shop.Charged shop way (Sql.outcome (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _ (booking => bookedKeeps shop way booking before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, bill) => finishedKeeps shop way id bill before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (owner => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )
```

`Http.Routes.everyRespond` is chapter 13's law. It wants the property with the routes' answer left open (`answer`), a proof for the library's 404 and for its 405, and one proof for each route in order. A route that only reads has `before`, or `(listedReads day).keeps before` as above. Add a route that marks a job done without charging, and this theorem stops compiling. The proofs go by place. With one left out, or one too many, the error says how many there are and how many the routes take, and lists the routes.

**Requests at once.** So far the others were assumed to keep the rule. They are requests too, so the assumption can go:

<!-- snippet: workshop.sw#every-mixture -->
```stitchwort
--| However many requests come, and however the things they do to the
--| database fall between one another, every finished job has its charge.
theorem everyMixtureKeepsCharged ∀ (shop: Shop) (turns: List (Sql.Turn Request)) (before: shop.Charged):
    (Sql.mixed (request => Sql.outcome (() => respond request)) shop turns).now.Charged :=
  Sql.everyMixtureKeeps Shop.Charged _ shop turns (request way now => everyRequestKeepsCharged now way request) before
```

`turns` is a list of what happens next: a request arrives, or one of those not finished does its next statement or transaction, or one stops and is never finished. `Sql.mixed` plays them on the model, and the law `Sql.everyMixtureKeeps` needs only the theorem about one request.

**Somewhere to start.** Both theorems begin with a shop that keeps the rule. So there must be one:

<!-- snippet: workshop.sw#empty -->
```stitchwort
--| A shop with no jobs has no finished job without a charge.
theorem emptyCharged: ({ jobs = [], charges = [] }: Shop).Charged := (j none => Void.impossible none)
```

Always prove this too. If a rule contradicts itself, no shop keeps it, and every theorem of the form "if the rule held before" can be proved and says nothing. A database that already has rows is not known to keep the rule: look, with a query such as `uncharged`.

**A rule where something runs out.** The theatre of [Something that runs out](#something-that-runs-out) must never have more seats sold and held than there are. Its rule counts every hold, run out or not:

<!-- snippet: theatre.sw#rule -->
```stitchwort
--| There are never more seats sold and held than there are. A hold that has
--| run out counts until it is given up, so there is no clock in this.
def Theatre.Fits (theatre: Theatre): Prop := theatre.holds.length ≤ seats

--| Giving up holds leaves no more than there were, whatever the time.
theorem releaseFits ∀ (theatre after: Theatre) (now: Instant) (fits: theatre.Fits)
    (done: (release now).apply theatre = Ok after):
    after.Fits :=
  rewrite (release now).savedIs theatre after done then arithmetic [List.lengthFilterLe theatre.holds _]

--| One more hold fits when the count was below the seats.
theorem holdFits ∀ (theatre after: Theatre) (now: Instant) (id: Nat)
    (free: (holds.value theatre ≥ seats) = False) (done: (hold now).Allows theatre (Ok (id, after))):
    after.Fits :=
  rewrite (hold now).savedIs theatre id after done then arithmetic

--| A sale is a hold as before.
theorem payFits ∀ (theatre after: Theatre) (id: Nat) (fits: theatre.Fits)
    (done: (pay id).apply theatre = Ok after):
    after.Fits :=
  rewrite (pay id).savedIs theatre after done then arithmetic [List.lengthMap theatre.holds _]
```

There is no time in this rule, and that is why it can be proved. A rule such as "sold, or still running now" would need a `now`, and every request has its own. The program with the mistake doesn't keep the rule above either, since it leaves the holds that have run out where they are.

Each write has a short argument: deleting holds leaves no more than there were, adding one is allowed only when there was room, and a sale changes no row's place in the count. The handlers follow, as before:

<!-- snippet: theatre.sw#rule-keeps -->
```stitchwort
--| A booking keeps the rule, whatever its clock says.
theorem bookedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now booked) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match released: (release now).apply theatre with
          | Err clash => fits
          | Ok left =>
            match full: holds.value left ≥ seats with
              | True => fits
              | False =>
                match ran: (hold now).onModel way left with
                  | Ok (id, after) => holdFits left after now id full (Sql.Add.onModelSaved _ way left after id ran)
                  | Err clash => fits

--| And so does a payment.
theorem paidKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (id: Nat) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now (() => paid id)) :=
  match saved: (pay id).apply theatre with
    | Ok after => payFits theatre after id fits saved
    | Err clash => fits
```

`now` is any time at all in both, so nothing is assumed of the clocks. In the last step each request comes with a time of its own, and these may be in any order:

<!-- snippet: theatre.sw#rule-mixture -->
```stitchwort
--| However many bookings and payments come, however they fall between one
--| another, and whatever the clock says to each, the seats sold and held fit.
theorem everyMixtureFits ∀ (theatre: Theatre) (turns: List (Sql.Turn (Instant, Ask))) (fits: theatre.Fits):
    (Sql.mixed ((now, ask) => Sql.outcomeAt now (() => answer ask)) theatre turns).now.Fits :=
  Sql.everyMixtureKeeps Theatre.Fits _ theatre turns
    ((now, ask) way theatre fits =>
      match ask with
        | Book => bookedKeeps theatre way now fits
        | Pay id => paidKeeps theatre way now id fits)
    fits

--| So at any moment the seats sold or still held are no more than there are.
theorem neverOversold ∀ (theatre: Theatre) (now: Instant) (fits: theatre.Fits):
    (theatre.holds.filter (takenAt now).holds).length ≤ seats :=
  arithmetic [List.lengthFilterLe theatre.holds _]

--| A theatre with no holds is one to start from.
theorem emptyFits: ({ holds = [] }: Theatre).Fits := arithmetic
```

`neverOversold` is what the theatre wanted to know: whatever time you ask about, the seats sold or still held then are no more than there are.

**The answer.** A service that refused everyone would keep the rule. To say something of the answer as well, use `Sql.keepsAnswering`. It takes one thing more, what is true of the shop left and the answer together:

<!-- snippet: workshop.sw#answers -->
```stitchwort
--| When finishing is answered with a success, the job has its charge.
theorem finishedAnswers ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (bill: Bill) (before: shop.Charged):
    Sql.keepsAnswering Shop.Charged
      (left answer =>
        match answer with
          | Ok (Ok response) => ∃ (c ∈ left.charges) => c.job = id
          | _ => Unit)
      shop
      way
      (Sql.outcome (() => finished id bill)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (jobById id).first.means way shop with
          | None => (before, byComputing)
          | Some job =>
            match saved: (finish id bill.pence.toNat).apply shop with
              | Ok after => (
                finishCharged shop after id bill.pence.toNat before saved,
                rewrite (finish id bill.pence.toNat).savedIs shop after saved then (_, Inl byComputing, byComputing)
              )
              | Err clash => (before, byComputing)
```

`Ok (Ok response)` is an answer that neither failed nor was refused. The proof is that of `finishedKeeps`, with a pair in each case: the rule, and the promise about the answer. `Sql.everyMixtureAnswers` is the law for all requests at once.

**After a `Fail`.** On the model the database never fails, so these theorems say nothing of a handler that catches a `Fail` outside a transaction and then uses the database again. Don't write one if you can help it: after a lost connection nobody knows whether the first write was saved. If you must, state its theorem with `Sql.keepsThroughFailures`; [sql-keeps-failures.sw](../../examples/accept/sql-keeps-failures.sw) has one.

**SQL text.** A handler that fetches a text with no `meaning` can't be proved to keep a rule. What is left to prove is then `Sql.NeedsMeaning "select …"`, which has no proof.

## What is trusted

`stitchwort audit` lists what a theorem rests on ([chapter 10](10-proofs.md)):

<!-- output: audit workshop.sw --no-search everyRequestKeepsCharged everyMixtureKeepsCharged -->
```
✓ everyRequestKeepsCharged
    rests on the meaning `latest` (workshop.sw:210) gives to the text `latestText`, which nothing checks against the text
✓ everyMixtureKeepsCharged
    rests on the meaning `latest` (workshop.sw:210) gives to the text `latestText`, which nothing checks against the text
audited 2 theorems: 0 failed, 0 with warnings, 2 passed
```

The meaning given to an SQL text is named under each theorem that mentions it: if `latest`'s function and its text disagree, the theorem is about the function. Here that route only reads, so the rule would survive it. With no names, `audit workshop.sw` goes over every theorem, and adds what `main` can do and which library functions the runtime runs as its own code ([chapter 12](12-write-a-service.md)).

Three more things stand between the theorems and the real service:

- **PostgreSQL does what the model says.** That is tested, by running generated statements on both and comparing, and not proved. That transactions behave as if they ran one at a time is PostgreSQL's own promise ([Transaction Isolation](https://www.postgresql.org/docs/current/transaction-iso.html)). That each request's own fall in the order it did them is our reasoning, for a single server and not for reads sent to a replica.
- **Nobody else writes the tables.** Another program, a migration or an `update` typed by hand has to keep the rule as well. A row put in with a number written by hand can also make a later booking `Taken`, which never happens on the model.
- **The library's own functions are used.** In a `Sql.Write` or a `Sql.Reading` put together by hand as a record, or a handler of your own for `Sql`, nothing checks that the SQL does what the model does.

Rows in no order are not among them. PostgreSQL may give the same rows in two orders, even twice in one transaction, and a theorem about every `way` is about all of those: a handler that leans on an order can't be proved, and needs an `orderBy` that ends with the key. The same row read twice by its key is the same row, where the rule has `keyed`: `Jobs.table.firstByKey .id id way.asked way shop keyed byComputing` says so ([sql-any-order.sw](../../examples/accept/sql-any-order.sw)).

## What isn't there

- A column holds text, whole numbers, truth values, moments (`timestamptz`, an `Instant`) or days (`date`, a `Date`), of the years 1 to 9999 and in UTC. There are no decimals, no `uuid`, no `json`, and no `timestamp` without a zone. `schema` leaves a column of another type, or one that the database generates, out of the schema file and says so, and the service can't use it. If such a column must be given and has no default, the service refuses to start.
- No count of the rows an update or a delete changed, only whether there were any (`setExisting`, `deleteExisting`). For the number, ask for `.total Sql.count` first, in the same transaction.
- One connection, and one request at a time, as in chapters 12 and 13. To answer more at once, run more copies.
- An add makes one number, and answers nothing else. Two rows that each need one are two adds in one `Sql.transaction`.
- `Sql.Migrate.command` signs in without a password. For a server that wants one, write the few lines round `Sql.Migrate.files` and `Sql.Migrate.apply` with your own settings.
