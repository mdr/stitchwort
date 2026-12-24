# 14. A service with a database

The desk of [chapter 13](13-a-service-that-remembers.md) keeps what it knows in a file and rewrites the whole file on every change. This chapter's service keeps it in PostgreSQL. It is a bicycle workshop: a bicycle is booked in as a job, a finished job is charged for, and an owner can ask what they have in.

You need to know SQL, and nothing of the library, `Std.Sql`. The plan of the chapter is the plan of the library:

- A table is described once, as a value. Queries and writes are values too, built from it with pipes.
- The database has a *model*: an ordinary record holding a list of rows for each table. Every query and write means something on the model, so tests run with no database, and theorems are about the model.
- The service's handlers perform the ability `Sql`. A test handles it with the model; `main` handles it with a connection to PostgreSQL. The handlers are the same code both times.

The whole program is [examples/workshop.sw](examples/workshop.sw). `POST /jobs` books a bicycle in, `POST /jobs/2/finish` finishes a job and charges for it, `GET /owners/ada/jobs` lists an owner's jobs, and `GET /takings` is everything charged so far.

## Records, and the model

<!-- snippet: workshop.sw#records -->
```stitchwort
--| A bicycle left for repair. The database numbers the jobs.
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }

--| What a finished job cost, in pence.
type Charge = { job: Nat, pence: Nat }

--| Everything the workshop's database holds: the model of it.
type Shop = { jobs: List Job, charges: List Charge }
```

A row of a table is a record. `Shop` is the model: all the service's tables, each as a list of its rows. Nothing here is the library's. A test writes a `Shop` as a literal, and a theorem says something about every `Shop`.

## Tables

<!-- snippet: workshop.sw#tables -->
```stitchwort
--| A charge is for a job: `charges.job` refers to `jobs.id`.
def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link "charges" (.charges) (.job) "jobs" (.jobs) (.id)

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of ((id: Nat) (bike owner: Text) (done: Bool) => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    (whole := job => byComputing)
    (key := (.id))
    |> .withMade (.id)
    |> .withReferrer Shop.chargeOf

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of ((job pence: Nat) => { job, pence }) |> .with (.job) |> .with (.pence))
    (whole := charge => byComputing)
    (key := (.job))
    |> .withReference Shop.chargeOf
```

A `Sql.Table Shop Job` says where the jobs are, in the database and in the model. `Sql.table` takes:

- the table's name in the database;
- where its rows are in the model, as the model's field: `(.jobs)`. This is the field itself (a `FieldOf Shop (List Job)`, [chapter 4](04-functions.md)), so the library knows how to read the rows and how to replace them;
- the `shape`: how a row is made from its columns, and which columns there are. `Sql.Shape.of` takes the function that builds the record, and each `.with (.bike)` adds one column, in the function's order. Again `.bike` is the field: the column's name is the field's, and no column name is written as text;
- `whole`, the proof that the columns given are the whole record: build a row from its own columns and you have the row. It is always `byComputing`, and it is what fails when two columns are swapped;
- the `key`, the primary key's column.

The pipes after it add what only some tables have: `.withMade (.id)` says the database numbers this column itself (`generated always as identity`; a row of such a table is added with `table.add`, below), and `.withUnique` adds a unique column (not used here).

A foreign key is a `Sql.Link`, a value of its own because both its tables name it: the table that holds the column says `.withReference`, and the table referred to says `.withReferrer`. That is also why the link is given both tables' names and rows and can't take them from the tables: each table is defined with the link, so the link can't be defined with the tables. With the link on both, the model refuses what the database would: a charge for a job that isn't there (the clash `Missing`), and deleting a job that has a charge (`StillUsed`).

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
```

`Schema.current` is the database's tables as they should be, as plain data: names, kinds, keys. It is a second description of the same tables, and it has two uses.

The first is here. `Jobs.table.faults Schema.current` lists what a table's description says that the schema doesn't, and the two theorems say the list is empty. Rename a column in the schema and the theorem fails when the file is checked, with the list as its message. So the Stitchwort side can't fall behind the schema without the build saying so.

The second use is when the service starts, when the schema is compared with the real database: that is in "The same program on PostgreSQL". There too you will see that this value is normally written by a tool from the migrations, not by hand.

## Queries and writes

<!-- snippet: workshop.sw#queries -->
```stitchwort
def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id

--| An owner's jobs, the oldest first.
def jobsOf (owner: Text): Sql.Ordered Shop Job Job := Jobs.table.all |> .whereIs (.owner) owner |> .orderBy (.id)

--| Everything charged so far, in pence.
def takings: Sql.One Shop Int := Charges.table.all.total (Sql.the (.pence)).sumOrZero
```

`Jobs.table.all` is every row, and each pipe narrows or orders it. `.whereIs (.owner) owner` is `where owner = $1`; the general form is `.where (.field) test`, with the tests `Sql.is x`, `Sql.atLeast x`, `Sql.atMost x`, `Sql.isNull` and `Sql.notNull`, and `.not` of any of them. A value is never spliced into the SQL: it travels beside the text.

The types say what kind of answer comes back. A `Sql.Query` is rows in no order. Once ordered it is a `Sql.Ordered`. A total of everything is a `Sql.One`, a single value: `sumOrZero` is `coalesce(sum(pence), 0)`, an `Int`, where plain `sum` would be an `Option Int`, because SQL's sum of no rows is null.

<!-- snippet: workshop.sw#writes -->
```stitchwort
--| Takes a bicycle in. The database gives the job its number.
def book (bike owner: Text): Sql.Add Shop := Jobs.table.add (id => { id, bike, owner, done = False })

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to (.done) True] (.id) (Sql.is id) |> .then (Charges.table.insert { job = id, pence })
```

A `Sql.Write` is one or more statements saved together or not at all: `.then` joins two. `set` is an `update`: the list says which columns get which values, and the field and test after it say which rows, as they do for `where`. `table.delete (.id) (Sql.is id)` is written the same way.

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

The last test is about a number nobody chooses. PostgreSQL promises only that a made number is one no row has; it leaves gaps and doesn't promise an order. So an add has no single meaning on the model. `add.run gap shop` is one allowed outcome, and a different `gap` gives a different number. A test that passes with one gap and fails with another was leaning on something no database promises; the test above checks only what both runs agree on.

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
def finished (id: Nat) (bill: Bill): {Sql Shop, Fail, Throw ApiError} Response := Sql.transaction (() =>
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

`save` answers `Result … Sql.Clash`: a clash is a constraint's refusal (a key taken, a row referred to that is missing), and it is a value because the service should decide what to tell the caller. Anything else that goes wrong with a database is a `Fail`, which the server turns into a 500.

`finished` reads, decides and writes, and those must not be separated by another request's write. `Sql.transaction` makes its body one transaction. `first` asks for one row at most.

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

`way` is `Kept` or `Reversed`: the order in which the model answers a query that has no `order by`, and which of two numbers an add makes. A real database may answer such a query in any order, so a test that passes only one way is leaning on luck. Run the tests that read rows both ways, as the takings test does.

## A rule about every request

The workshop has a rule its database can't hold as a constraint, because it is about two tables: every finished job has its charge.

<!-- snippet: workshop.sw#rule -->
```stitchwort
--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id
```

It is a statement about a `Shop`. The claim to prove is that if it holds before a request it holds after, whatever the request is. First, the two writes keep it:

<!-- snippet: workshop.sw#writes-keep -->
```stitchwort
--| Finishing keeps the rule: the job it marks is the one it charges for.
theorem finishCharged ∀ (shop after: Shop) (id pence: Nat) (before: shop.Charged)
    (done: (finish id pence).apply shop = Ok after):
    after.Charged :=
  (rewrite (finish id pence).savedIs shop after done then
    (j member wasDone =>
      match List.memMapIf _ _ _ j member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound (.id) id old isIt).flipped)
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

Then the whole service:

<!-- snippet: workshop.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, every finished job still has its
--| charge. Proof idea: the law of whole services
--| (`Http.Routes.everyRespond`) asks one proof for each route; a route
--| that only reads leaves the shop as it was, and the two that write lean
--| on the two theorems above.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    ((Sql.onModel shop way (() => Fail.toResult (() => Throw.toResult (() => respond request)))).fst).Charged :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, Sql Shop} Response := () => answer ()
      ((Sql.onModel shop way (() => Fail.toResult (() => Throw.toResult service))).fst).Charged)
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (booking =>
          match ran: (book booking.bike booking.owner).onModel way shop with
            | Ok (id, after) =>
              bookCharged shop after booking.bike booking.owner id before (Sql.Add.onModelSaved _ way shop after id ran)
            | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        ((id, bill) =>
          match Sql.Closed.aroundIs with
            | Witness closed same =>
              rewrite same then
                match found: (jobById id).first.means way shop with
                  | None => before
                  | Some job =>
                    match saved: (finish id bill.pence.toNat).apply shop with
                      | Ok after => finishCharged shop after id bill.pence.toNat before saved
                      | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (owner => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )
```

The statement is about `respond` itself, run on the model: any shop that keeps the rule, either `way`, any request. `Http.Routes.everyRespond` is chapter 13's law. It wants the property with the routes' answer left open (`answer`), a proof for the library's 404 and for its 405, and one proof for each route in order.

Each route's proof is the handler's own case analysis. The booking route splits on what the model answered the add, `onModel`. `Sql.Add.onModelSaved` says that a saved one was saved as a database may save it, which is what `bookCharged` asks, so the proof never says how the model chose the number. The finishing route opens the transaction (`Sql.Closed.aroundIs`), then splits as the handler does: on the first row the query means on the model (`first.means`), which is no job or some job, and then on the write, saved (`finishCharged`) or refused. Everything that only reads, and every refusal, leaves the shop as it was, which is `before`. Add a route that marks a job done without charging, and this theorem stops compiling.

The theorem is about the model. What makes it a fact about the real service is that the handlers are the same, and that PostgreSQL does what the model says each statement does: the next section says how far that is checked.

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
--| What the check of the database noted on connecting, printed before
--| the first request is taken.
def noted (notes: List Text): {IO} () := notes.forEach (note => IO.print "the database: ${note}")

def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (notes := noted) (() =>
          Http.serveWith (port := settings.port) (request => respond request))))))
```

`Sql.overPostgres settings schema body` handles `Sql` with a connection. It needs the real network, the clock and randomness (for the sign-in), so it stands outside the server: `Http.serveWith` takes a function from a request, where `Http.serve` takes a list of routes, and it is the one to use when the handlers perform an ability handled round the server.

**Settings and the password.** A `Postgres.Settings` is the address, the user and the database, with `signIn` saying how to sign in. `Postgres.Settings.fromEnv "WORKSHOP_DB"` reads one from the environment: `WORKSHOP_DB_HOST` (127.0.0.1 if it isn't set), `WORKSHOP_DB_PORT` (5432), `WORKSHOP_DB_USER` (which must be set), `WORKSHOP_DB_NAME` (the user's name) and `WORKSHOP_DB_PASSWORD`. A missing user, or a port that isn't one, is a `Fail` that names the variable. The password is kept as a `Secret` ([chapter 13](13-a-service-that-remembers.md)), which no message shows, and signs in by SCRAM-SHA-256 (`Password`), which never sends it; with none set, none is sent. A service that wants something else updates the record or builds one by hand. The connection itself is not encrypted: there is no TLS yet, so the database should be on the same machine or a private network.

**What the schema argument is for.** On every connection, before anything else, the database's own catalogue is read and compared with `Schema.current`. A missing table or column, a column of another type, a different key, a foreign key that differs, a trigger or a rule on a table: each is a *stop*, and the service fails at the start with the list, before it listens:

```
error: the database is not what the schema says:
stop: the database has none of this program's tables: run the migrations on it, then start again (the command is `apply HOST PORT USER DATABASE MIGRATIONS`, given to the program that calls `Sql.Migrate.command`)
```

That is this chapter's service started on an empty database; [Running it](#running-it) has the command filled in. On a database where only some of the migrations have run, the list names each file that has not.

Differences that can't change what a statement means (an extra table, an extra column that may be null) are *notes*, which `notes := noted` prints. So there are two checks in a chain: the tables fit the schema, proved when the program is compiled; and the schema fits the database, checked when it connects. A service never runs statements against tables other than the ones its theorems were about.

**Migrations.** The tables are made by numbered SQL files; this service has one, [examples/workshop/migrations/0001_workshop.sql](examples/workshop/migrations/0001_workshop.sql), two `create table` statements. They are run by a program of their own, [examples/workshop-migrate.sw](examples/workshop-migrate.sw), a few lines round `Sql.Migrate.command`:

<!-- snippet: workshop-migrate.sw@main -->
```stitchwort
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why
```

It is apart from the service so that it can run when the service's own source no longer compiles against the old tables. `apply` runs the files not yet run, each in a transaction, and records each with a hash of its text; a recorded file that has since changed stops it. `schema` runs them on a scratch database and writes `Schema.current` from what they made, with the list of migrations in it: that list is how the service knows, at the start, that the database is behind. The `Schema.current` above was written that way (into a file of its own, which a project imports; here it is pasted into the one file). Nothing applies migrations when the service starts. The order of a change is: write the migration, write the schema again, fix what no longer compiles (the `faults` theorems say what), run `apply`, start the new service.

**A conflict.** Every transaction is serializable, the strictest level, so a transaction's body can be read as if it ran alone. The price is that PostgreSQL may refuse one whose reads another transaction has made stale. `overPostgres` then runs the body again from its beginning, up to `tries` times (3 unless said). That is safe because of the body's row: it can ask the database, refuse and fail, and nothing else, so running it twice does nothing twice. A body that is out of tries fails, and nothing of it is saved.

**A lost connection.** The operation that met it fails, with `Fail`: the request gets a 500, and the service goes on. The next operation connects again (one attempt, compared with the schema again). What is safe to send again is sent again: a read, or a transaction whose `COMMIT` had not been sent. A `COMMIT` whose answer was lost is never sent again, since it may have been saved; the failure says that nobody knows.

## Running it

With a PostgreSQL on this machine and a database `workshop` owned by a user `workshop`:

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

## SQL text, for what a query can't say

The pipes cover selects of one table, joins, groups and totals. They don't cover everything SQL can say: a window function, say. For those, write the SQL:

<!-- snippet: workshop.sw#text -->
```stitchwort
type Latest = { owner: Text, bike: Text }

--| Each owner's most recent jobs, as many as asked for. A query built
--| with pipes can't number the rows of each group; a window function
--| does, so this one is written as SQL and read against the schema when
--| the file is checked.
def latestText: Sql.Checked Schema.current Nat Latest := {
  written = Sql.written "with ranked as (select owner, bike, row_number() over (partition by owner order by id desc) as place from jobs) select owner, bike from ranked where place <= $1"
    (Sql.Shape.of ((owner bike: Text) => { owner, bike }) |> .column "owner" .owner |> .column "bike" .bike),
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

On a database the text is what runs. The model can't run SQL, so `meaning` gives it a function to answer with instead: what you say the text means. Tests and theorems use the function.

## What is trusted

`stitchwort audit` lists what a program's facts rest on ([chapter 10](10-proofs.md)):

<!-- output: audit workshop.sw --no-search -->
```
✓ everyRequestKeepsCharged
    rests on the meaning `latest` (workshop.sw:201) gives to the text `latestText`, which nothing checks against the text
What `main` trusts beyond the kernel (each explained by `--trust`):
  outside itself, it can do 17 things:
    IO.print, clock.now, clock.elapsed, clock.pause, env.get, entropy.bytes, net.listen, net.accept,
    net.connect, net.receive, net.send, net.finish, net.close, net.stopListening, stop.heed,
    stop.doing, stop.asked
  64 definitions run as the runtime's own code, not as written:
    Bytes.append, Bytes.concat, Bytes.decEq, Bytes.drop, Bytes.find, Bytes.get, Bytes.length,
    Bytes.slice, Bytes.startsWith, Bytes.take, Bytes.toText, Bytes.toTextLossy, Bytes.uncons,
    Crypto.hmacSha256, Crypto.pbkdf2HmacSha256, Crypto.sameBytes, Crypto.sha256, Crypto.xor,
    Effect.bind, Effect.bindD, Effect.foldComp, Effect.foldD, Effect.lift, Effect.mapSig, Effect.now,
    Effect.pfix, Effect.runPure, Effect.translate, Int.add, Int.compare, Int.decEq, Int.leq,
    Int.less, Int.natAbs, Int.neg, Int.sub, Int.toNatChecked, Int.toText, Nat.add, Nat.divFuel,
    Nat.equal, Nat.leq, Nat.mul, Nat.sub, Nat.toInt, Nat.toText, Text.append, Text.compare,
    Text.concat, Text.contains, Text.decEq, Text.drop, Text.fromList, Text.isEmpty, Text.join,
    Text.length, Text.repeat, Text.splitList, Text.take, Text.toInt, Text.toList, Text.toNat,
    Text.trim, Text.utf8
  1 meaning given to SQL text, which nothing checks against the text:
    latest
audited 5 theorems and 7 generated lemmas: 0 failed, 0 with warnings, 12 passed
```

The last list is the one this chapter adds. Nothing checks `latest`'s function against its text, so a theorem that leans on it holds on a database only as far as the two agree; `audit` names each such meaning, and names it again under any theorem that rests on it. `everyRequestKeepsCharged` is one: it is about every route of `respond`, and on the model the route `/owners/latest` is answered by that function. Here the route only reads, so the rule would survive a wrong meaning; `audit` doesn't look that far, and says what the theorem's statement mentions.

What else stands between the theorem and the real service is not in the list, because it is the library's and not this program's. The model says what each statement the pipes build means; that PostgreSQL agrees is tested, not proved, by running generated statements on both and comparing (`task test:postgres`). And the theorem is about one request at a time on the model: that concurrent requests behave as some order of single ones is what serializable transactions promise.

## What isn't there

- No TLS, as said above.
- One connection, and one request at a time, as in chapters 12 and 13.
- A made number is all an add answers, and one add makes one number. Two rows that each need a made number are two adds in one `Sql.transaction`.
- Migrations are not applied at the start, and `Sql.Migrate.command` signs in without a password. For a server that wants one, write the few lines round `Sql.Migrate.files` and `Sql.Migrate.apply` with your own settings.
