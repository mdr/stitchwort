# 14. A service with a database

The desk of [chapter 13](13-a-service-that-remembers.md) keeps what it knows in a file and rewrites the whole file on every change. This chapter's service keeps it in PostgreSQL. It is a bicycle workshop: a bicycle is booked in as a job, a finished job is charged for, and an owner can ask what they have in.

You need to know SQL, and nothing of the library, `Std.Sql`. The plan of the chapter is the plan of the library:

- A table is described once, as a value. Queries and writes are values too, built from it with pipes.
- The database has a *model*: an ordinary record holding a list of rows for each table. Every query and write means something on the model, so tests run with no database, and theorems are about the model.
- The service's handlers perform the ability `Sql`. A test handles it with the model; `main` handles it with a connection to PostgreSQL. The handlers are the same code both times.

The whole program is [examples/workshop.sw](examples/workshop.sw). `POST /jobs` books a bicycle in, `POST /jobs/2/finish` finishes a job and charges for it, `GET /owners/ada/jobs` lists an owner's jobs, and `GET /takings` is everything charged so far. Near the end the workshop grows, with a second migration, a join and a total for each group: that part is [examples/workshop-mechanics.sw](examples/workshop-mechanics.sw).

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
    (Sql.Shape.of (id bike owner done => { id, bike, owner, done })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done))
    (key := (.id))
    |> .withMade (.id)
    |> .withReferrer Shop.chargeOf

def Charges.table: Sql.Table Shop Charge :=
  Sql.table "charges"
    (.charges)
    (Sql.Shape.of (job pence => { job, pence }) |> .with (.job) |> .with (.pence))
    (key := (.job))
    |> .withReference Shop.chargeOf
```

A `Sql.Table Shop Job` says where the jobs are, in the database and in the model. `Sql.table` takes:

- the table's name in the database;
- where its rows are in the model, as the model's field: `(.jobs)`. This is the field itself (a `FieldOf Shop (List Job)`, [chapter 4](04-functions.md)), so the library knows how to read the rows and how to replace them;
- the `shape`: how a row is made from its columns, and which columns there are. `Sql.Shape.of` takes the function that builds the record, and each `.with (.bike)` adds one column, in the function's order. Again `.bike` is the field: the column's name is the field's, and no column name is written as text. The compiler checks that a row built again from its own columns is the same row, so two swapped columns are an error that names them, even when both are `Text`;
- the `key`, the primary key's column.

The pipes after it add what only some tables have: `.withMade (.id)` says the database numbers this column itself (`generated always as identity`; a row of such a table is added with `table.add`, below), and `.withUnique` adds a unique column ([used below](#a-column-that-may-be-null-and-a-unique-one)).

A foreign key is a `Sql.Link`, a value of its own because both its tables name it: the table that holds the column says `.withReference`, and the table referred to says `.withReferrer`. That is also why the link is given both tables' names and rows and can't take them from the tables: each table is defined with the link, so the link can't be defined with the tables. With the link on both, the model refuses what the database would: a charge for a job that isn't there (the clash `Missing`), and deleting a job that has a charge (`StillUsed`). The two columns must hold the same kind of thing. A link from a number to a text is refused where it is written, and the error names both columns. A pipe left out, or the two pipes given different links, is found by the two theorems of the next part.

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

`Schema.current` is the database's tables as they should be, as plain data: names, kinds, keys. It is a second description of the same tables, and it has two uses.

The first is here. `Jobs.table.faults Schema.current` lists what a table's description says that the schema doesn't, and the two theorems say the list is empty. Rename a column in the schema and the theorem fails when the file is checked, with the list as its message. So the Stitchwort side can't fall behind the schema without the build saying so, as long as each table has its theorem. Nothing in the language asks for one, so the tables are also put in a list, `Tables.all`, which `main` gives to the service's start.

The second use is when the service starts. The schema is compared with that list and with the real database: that is in "The same program on PostgreSQL". There too you will see that this value is normally written by a tool from the migrations, not by hand.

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

A `Sql.Write` is one or more statements saved together or not at all: `.then` joins two. `set` is an `update`: the list says which columns get which values, and the field and test after it say which rows, as they do for `where`. `table.delete (.id) (Sql.is id)` is written the same way. One that matches no row is saved all the same, having changed nothing, as in SQL. When there must be a row, write `setExisting` or `deleteExisting`, which are refused if there is none ([used below](#a-column-that-may-be-null-and-a-unique-one)).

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

**What goes wrong without it.** The service still compiles, and its tests still pass. Think of a race's results, where a runner who has withdrawn can't finish. The handler reads the runner, sees that they are still in the race, and records the finish. Without a transaction, another request can withdraw the runner between the read and the write. Both requests are answered as if all were well, and the results hold a runner who has withdrawn. That was seen on a real database, with two copies of a service. With the transaction, the same steps gave one success and one 409.

The tests don't point this out: on the model one request is answered alone, so nothing comes between its read and its write. A theorem does, if it is stated with `Sql.keeps`, as the one [below](#a-rule-about-every-request) is: for the race's handler without its transaction it can't be proved. A handler nobody proves anything about gets no such help. So make it a habit: a handler that reads and then writes does both inside one `Sql.transaction`.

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

`way` says which of the answers a database may give the model gives: the order of the rows of a query that has no `order by`, and the numbers the adds make. `Kept` and `Reversed` are two ways to run a test with, one for each order, and each makes its own numbers. To choose the numbers, write the way as a record: with `{ reversed = False, numbers = [7, 3] }` the first add makes 7 and the second 3. A proof that needs the order splits on `way.reversed`, which is `True` or `False`. A real database may answer such a query in any order, so a test that passes only one way is leaning on luck. Run the tests that read rows both ways, as the takings test does.

## A rule about every request

The workshop has a rule its database can't hold as a constraint, because it is about two tables: every finished job has its charge.

<!-- snippet: workshop.sw#rule -->
```stitchwort
--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id
```

It is a statement about a `Shop`. The claim to prove is that if it holds before a request it holds after, whatever the request is, and whatever other requests do meanwhile. First, the two writes keep it:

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

A rule about two tables may also need what a foreign key says: that after a saved delete no row is left pointing at a removed one. The laws `deleteIntact`, `setIntact` and `changeIntact` of a table say it for each link in its `withReferrer`, and `Sql.Link.intactFinds` then gives, for a row that points, the row it points at.

Then the whole service:

<!-- snippet: workshop.sw#every-request -->
```stitchwort
--| Whatever is asked of the service, every finished job still has its
--| charge, with other requests using the database too. Proof idea: the
--| law of whole services (`Http.Routes.everyRespond`) asks one proof for
--| each route; a route that only reads leaves the shop as it was, and the
--| two that write lean on the two theorems above.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => Throw.toResult (() => respond request))) :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, Sql Shop} Response := () => answer ()
      Sql.keeps Shop.Charged shop way (() => Fail.toResult (() => Throw.toResult service)))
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

The statement is about `respond` itself, on the model: any shop that keeps the rule, any `way`, any request. `Sql.keeps Shop.Charged shop way body` says that `body`, begun in `shop`, keeps the rule while others use the database too. The rule holds when `body` ends. It also holds at every *gap*: a point between two things `body` does to the database that aren't in one transaction. There others may change the shop, so after a gap `body` goes on from any shop at all that keeps the rule.

A handler that is one `fetch`, one `save` or one transaction has no gap. Every handler here is one of these, so gaps never come up in this proof. A handler with a gap is not always wrong: `finished` without its transaction would still keep this rule, because `finish` marks and charges in one write, and that keeps the rule in whatever shop it finds. Its proof gives a pair at the gap, that the rule holds there and what happens from any later shop. [examples/accept/sql-keeps.sw](../../examples/accept/sql-keeps.sw) has that proof, and one for a handler that makes one call to another service, between a read and a transaction. That theorem holds for any price the other service may give, but only for one call: it is about a stand-in for the service that always answers alike. A handler that asks twice needs a stand-in that can answer differently each time, and one that must bear a failed call needs a stand-in that can fail. [sql-keeps-race.sw](../../examples/accept/sql-keeps-race.sw) has the race's handler, and proves that without its transaction it doesn't keep its rule.

The proof is a call of `Http.Routes.everyRespond`, chapter 13's law. It wants the property with the routes' answer left open (`answer`), a proof for the library's 404 and for its 405, and one proof for each route in order.

Each route's proof is the handler's own case analysis. The booking route splits on what the model answered the add, `onModel`. `Sql.Add.onModelSaved` says that a saved one was saved as a database may save it, which is what `bookCharged` asks, so the proof never says how the model chose the number. Because the theorem is for every `way`, it is for every number the database may make. If a transaction adds twice, the second add is answered `way.next`, since the first has used a number; [sql-keeps-numbers.sw](../../examples/accept/sql-keeps-numbers.sw) has such a proof. The finishing route opens the transaction (`Sql.Closed.aroundIs`), then splits as the handler does: on the first row the query means on the model (`first.means`), which is no job or some job, and then on the write, saved (`finishCharged`) or refused. Everything that only reads, and every refusal, leaves the shop as it was, which is `before`. Add a route that marks a job done without charging, and this theorem stops compiling.

A handler with a loop needs a word more. Take one that asks for the jobs, then for each job's parts, one query for each. It only reads, so it can't break a rule, but `before` alone doesn't prove it: how many queries there are isn't known. `Sql.Steps` says that every single step of a program keeps the rule, and `Sql.Steps.flatMap`, `.map` and `.forEach` take a loop at one go:

<!-- snippet: ../../../examples/accept/sql-keeps-loop.sw@listing,listingKeeps -->
```stitchwort
def listing: {Sql Shop, Fail, Throw Text} List Text :=
  Sql.transaction (() => Jobs.table.all.fetch.flatMap (job => (partsOf job.id).fetch.map .name))

theorem listingKeeps ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (before: rule shop):
    Sql.keeps rule shop way (() => Fail.toResult (() => Throw.toResult (() => listing))) :=
  Sql.Steps.keeps (Sql.Steps.transaction (now way kept => Sql.Steps.flatMap (job now way kept => byComputing))) before
```

The function is about one turn of the loop. Each step that reads is given the shop it finds, any that keeps the rule, and goes on; `byComputing` is the end. When the handler does more after the loop, `flatMapThen` takes a second function about that. A loop that writes is proved the same way when each turn keeps the rule by itself, from any shop that keeps it. A handler that keeps the rule only because of what it read just before it wrote isn't proved like this: open the transaction, as above. For a handler that reads the clock too, `Sql.StepsWithClock` has laws of the same names.

A rule may also need what the database promises of the table's key: that no two jobs have one number. On the model a shop could have two, so the rule has to say it: `Jobs.table.Keyed shop`. Then `Sql.Table.sameRow` says that two jobs with one number are one job, and after each write a line proves it again: `Sql.Table.setKeyed (.id) (Sql.is id) done` for a `set` of the job with that number, `Sql.Table.addKeyed done` for an `add`, and so on. It is so whatever number the database makes. The shop at the start must have it, as a real table with that key does. [sql-keeps-loop.sw](../../examples/accept/sql-keeps-loop.sw) has these proofs.

That is one request, with others assumed to keep the rule. The others are requests too, so the assumption can go:

<!-- snippet: workshop.sw#every-mixture -->
```stitchwort
--| However many requests come, and however the things they do to the
--| database fall between one another, every finished job has its charge.
theorem everyMixtureKeepsCharged ∀ (shop: Shop) (turns: List (Sql.Turn Request)) (before: shop.Charged):
    (Sql.mixed
      (request => () => Fail.toResult (() => Throw.toResult (() => respond request)))
      shop
      turns).now.Charged :=
  Sql.everyMixtureKeeps Shop.Charged _ shop turns (request way now => everyRequestKeepsCharged now way request) before
```

`Sql.mixed serve shop turns` plays a mixture of requests on the model. `turns` is a list that says what happens next: a request arrives, or one of those not finished does its next statement or transaction, or one of them stops and is never finished. So any number of requests can be under way at once, and what one does can fall anywhere between what others do. `Sql.everyMixtureKeeps` is the library's law: if each request keeps the rule in the sense of `Sql.keeps`, then every mixture does. Its proof is the library's; the service gives only the theorem about one request.

Both theorems begin with a shop that keeps the rule: `(before: shop.Charged)`. So there must be one. The empty shop does:

<!-- snippet: workshop.sw#empty -->
```stitchwort
--| A shop with no jobs has no finished job without a charge.
theorem emptyCharged: ({ jobs = [], charges = [] }: Shop).Charged := (j none => Void.impossible none)
```

Always prove this one too. If a rule contradicts itself, no shop keeps it, and every theorem of the form "if the rule held before" can be proved and says nothing. It also says where a service may start: on new, empty tables the rule holds. On a database that already has rows, or after a migration that fills a column, nothing here says that it holds. Check that yourself, with a query that looks for a finished job with no charge.

The theorems are about the model. Three things make them facts about the real service:

- The handlers are the same.
- PostgreSQL does what the model says: each statement does what it does on the model, and statements and transactions from many requests behave as if they had run one after another. [What is trusted](#what-is-trusted) says how far that is checked.
- No handler catches a `Fail` from the database outside a transaction and then uses the database again. `Sql.keeps` is about a model that never answers with a `Fail`, so these theorems have not looked at such code. Another statement does, below.

The third is about your own handlers. A `Fail` is not rare. A healthy but busy database gives one when a statement or a transaction meets a conflict on each of its three tries. And when the connection is lost during a `save`, the `Fail` says that nobody knows whether the row was saved. It is tempting to catch that and save again, and the second `save` is in code that no proof has seen. So let a `Fail` from the database end the request, as every handler here does: the server answers 500, and the caller may ask again. (A `Fail` caught inside a transaction does no harm: then nothing of that transaction is saved, and it fails as a whole.)

If a handler has to go on after a `Fail`, state its theorem with `Sql.keepsThroughFailures`. There every statement and transaction may fail, and what failed may have been saved all the same, perhaps only later. A handler that stops at a `Fail`, or catches it and only answers something, has the proof it has with `Sql.keeps`. One that goes on has to show that what it does next keeps the rule too, whatever shop it finds. `Sql.everyMixtureKeepsThroughFailures` is the law for all requests together. [sql-keeps-failures.sw](../../examples/accept/sql-keeps-failures.sw) has a handler that looks whether its write arrived before it saves again. That is safe for a charge, because a job can have only one: if the first write arrives after all, one of the two is refused. It is not safe for a booking. The database makes a new number for each, so the bicycle could be booked twice, and the rule above would not notice, because it says nothing of that.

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
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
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

Differences that can't change what a statement means (an extra table, an extra column that may be null) are *notes*, which `notes := noted` prints. So there are two checks in a chain: the tables fit the schema, proved when the program is compiled; and the schema fits the database, checked when it connects.

The first can be forgotten, so `tables := Tables.all` has it made at the start as well. A listed table that differs from the schema stops the service before it connects, theorem or no theorem. A table of the schema that isn't in the list is a note, and so is giving no list at all.

With both checks made, a service never runs statements against tables other than the ones its theorems were about.

**Migrations.** The tables are made by numbered SQL files; this service has one, [examples/workshop/migrations/0001_workshop.sql](examples/workshop/migrations/0001_workshop.sql), two `create table` statements. They are run by a program of their own, [examples/workshop-migrate.sw](examples/workshop-migrate.sw), a few lines round `Sql.Migrate.command`:

<!-- snippet: workshop-migrate.sw@main -->
```stitchwort
def main (): {IO, Fail} () :=
  match Net.real (() =>
    Entropy.system (() => Clock.real (() => Files.onDisk (() => Sql.Migrate.command (IO.args ()))))) with
    | Ok _ => ()
    | Err why => Fail.fail why
```

It is apart from the service so that it can run when the service's own source no longer compiles against the old tables. `apply` runs the files not yet run, each in a transaction, and records each with a hash of its text; a recorded file that has since changed stops it. When a file fails, `apply` names it and, in a file of several statements, the statement (its number and first words), shows all that PostgreSQL said, and stops; nothing of that file is kept, unless a `do` or `call` in it committed for itself. A file may take as long as it needs: `apply` sets no limit, and tries the connection every 30 seconds, so that a server that has gone is still noticed. An argument that can't be right, such as a port that isn't a number, is refused by name before anything is reached. `schema` runs them on a scratch database and writes `Schema.current` from what they made, with the list of migrations in it: that list is how the service knows, at the start, that the database is behind. The `Schema.current` above was written that way (into a file of its own, which a project imports; here it is pasted into the one file). Nothing applies migrations when the service starts. [A second migration](#a-second-migration) goes through a change step by step, with both commands written out.

**A conflict.** Every transaction is serializable, the strictest level, so a transaction's body can be read as if it ran alone. The price is that PostgreSQL may refuse one whose reads another transaction has made stale. `overPostgres` then runs the body again from its beginning, up to `tries` times (3 unless said). That is safe because of the body's row: it can ask the database, refuse and fail, and nothing else, so running it twice does nothing twice. A body that is out of tries fails, and nothing of it is saved.

**A lost connection.** The operation that met it fails, with `Fail`: the request gets a 500, and the service goes on. The next operation connects again (one attempt, compared with the schema again). What is safe to send again is sent again: a read, or a transaction whose `COMMIT` had not been sent. A `COMMIT` whose answer was lost is never sent again, since it may have been saved; the failure says that nobody knows.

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
2. Check the program, and fix what no longer fits. `jobsFit` fails and names the columns `jobs.mechanic` and `jobs.taken`; once `Job` has the fields, so does each place that builds a `Job`. A new table needs its own `faults` theorem and a place in `Tables.all`. Nothing asks for them when the program is checked; the service's notes at the start name a table of the schema that isn't in the list.
3. Run the tests: they need no database.
4. Stop the old service and run the new file on the real database. `apply` skips the first file, which it has recorded:

   ```sh
   $ stitchwort run workshop-migrate.sw -- apply 127.0.0.1 5432 workshop workshop workshop-mechanics/migrations
   0002_mechanics.sql: run and recorded, in one transaction
   ```

5. Start the new service.

Started before step 4, the new service stops and says that `0002_mechanics.sql` has not been run. Started after it, the old one stops too, because the database is ahead of it.

For a build script there is `schema --check`, with the same arguments after it. It writes nothing, and fails if the schema file isn't what the migrations give, which is how a forgotten step 1 is found.

## A column that may be null, and a unique one

The new parts are in a second program, [examples/workshop-mechanics.sw](examples/workshop-mechanics.sw), which has only what is new and the tables it needs. In the real service they go beside the old routes, and the theorem about every request asks one more proof for each new route.

<!-- snippet: workshop-mechanics.sw#records -->
```stitchwort
--| Someone who mends bicycles. No two have the same name.
type Mechanic = { id: Nat, name: Text }

--| A bicycle left for repair. `mechanic`, and when the job was `taken` on,
--| are `None` until somebody takes it on.
type Job = {
  id: Nat,
  bike: Text,
  owner: Text,
  done: Bool,
  mechanic: Option Nat,
  taken: Option Instant
}

--| What a finished job cost, in pence.
type Charge = { job: Nat, pence: Nat }

type Shop = { mechanics: List Mechanic, jobs: List Job, charges: List Charge }
```

A column that may be null is an `Option`: `mechanic: Option Nat` is `None` until somebody takes the job on. A column that is `not null` is the plain type. If the two sides disagree, the `faults` theorem says so. `taken` is a moment, an `Instant` ([std](../../crates/elab/src/std/Instant/Instant.sw)), in a `timestamptz` column: always UTC, to the microsecond. A day with no time is a `Date`, in a `date` column.

<!-- snippet: workshop-mechanics.sw#tables -->
```stitchwort
--| A job may have a mechanic: `jobs.mechanic` refers to `mechanics.id`.
def Shop.mechanicOf: Sql.Link Shop Job Mechanic := Sql.link "jobs" (.jobs) (.mechanic) "mechanics" (.mechanics) (.id)

def Mechanics.table: Sql.Table Shop Mechanic :=
  Sql.table "mechanics"
    (.mechanics)
    (Sql.Shape.of (id name => { id, name }) |> .with (.id) |> .with (.name))
    (key := (.id))
    |> .withMade (.id)
    |> .withUnique (.name)
    |> .withReferrer Shop.mechanicOf

def Jobs.table: Sql.Table Shop Job :=
  Sql.table "jobs"
    (.jobs)
    (Sql.Shape.of (id bike owner done mechanic taken => { id, bike, owner, done, mechanic, taken })
      |> .with (.id)
      |> .with (.bike)
      |> .with (.owner)
      |> .with (.done)
      |> .with (.mechanic)
      |> .with (.taken))
    (key := (.id))
    |> .withMade (.id)
    |> .withReference Shop.mechanicOf
    |> .withReferrer Shop.chargeOf
```

`.withUnique (.name)` is the `unique` of the migration. The link from a job to its mechanic is written as the one from a charge to its job was, though it starts from a column that may be null: a job with no mechanic refers to nothing, and is allowed. `jobs` now has a link in each direction, so it has both pipes. `Charges.table` is as before.

<!-- snippet: workshop-mechanics.sw#waiting -->
```stitchwort
--| The unfinished jobs nobody has taken on, the oldest first.
def waiting: Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .whereIs (.done) False |> .where (.mechanic) Sql.isNull |> .orderBy (.id)

--| How many jobs were taken on each day. A day is UTC's.
def takenPerDay: Sql.Ordered Shop (Sql.Group (Option Date) Nat) (Sql.Group (Option Date) Nat) :=
  Jobs.table.all
    |> .where (.taken) Sql.notNull
    |> .groupBy (Sql.dayOf (.taken)) Sql.count
    |> .ordered Sql.byKey.ascending
```

`Sql.isNull` finds the nulls. To compare with a value, give an `Option`: `.whereIs (.mechanic) (Some 2)`. `Sql.dayOf` is the day a moment is on, by UTC's midnights and not the database's time zone.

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
  let take := [Sql.to (.mechanic) (Some mechanic), Sql.to (.taken) (Some (Clock.now ()))]
  match (Jobs.table.setExisting take (.id) (Sql.is job)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_job" "no job has that number"
    | Err _ => Http.refuse Status.conflict "no_such_mechanic" "no mechanic has that number"
```

A name that somebody has is `Taken "mechanics"`, and `hired` answers it with a 409. There is no need to look for the name first. The database decides, so two requests with one name can't both be saved. `Taken` also stands for a primary key that is taken; it names the table and not the column.

`given` doesn't read first either. With a plain `set` it would have to: an update or a delete that matches no row answers `Ok`, so a job that isn't there would be a 204. `setExisting` is the same statement, refused with the clash `NoSuchRow` when the database says it changed no row, and that is the 404. `deleteExisting` and `changeExisting` are `delete` and `change` in the same way. In a write of several steps the refusal is the whole write's: nothing of it is saved. The laws are those of the plain writes: `Jobs.table.setExistingSaved` says that one that was saved is a `set` that was saved, and that there was a row, and `setExistingRefused` that `NoSuchRow` is answered only when there was none. `Http.noContent` is a 204, an answer with no body.

The time is the service's `Clock.now ()` and not SQL's `now()`, so a test sets it, with `Clock.fixed`. `Http.noContent` is a 204, an answer with no body.

The test runs the service on the model, as before (`statuses` is `served` with only the status codes kept):

<!-- snippet: workshop-mechanics.sw#statuses -->
```stitchwort
test "a name that is taken is a 409, whichever way the database answers" :=
  let hire := Http.Test.post "/mechanics" ({ name = "kit" }: Hire)
  statuses Kept [hire, hire] == [201, 409] ∧ statuses Reversed [hire, hire] == [201, 409]
```

## A join, and a total for each group

Who has which bicycle is in two tables:

<!-- snippet: workshop-mechanics.sw#joins -->
```stitchwort
@[json]
type Assigned = { bike: Text, mechanic: Text, taken: Option Instant }

--| Each job somebody has taken on, with the mechanic's name and when.
def assigned: Sql.Ordered Shop (Sql.Joined Job Mechanic) Assigned :=
  Jobs.table.all.join Mechanics.table.all Shop.mechanicOf.toTarget
    |> .ordered (Sql.ofLeft (.id)).ascending
    |> .select
      (Sql.Choice.of (bike mechanic taken => { bike, mechanic, taken })
        |> .with (Sql.ofLeft (.bike))
        |> .with (Sql.ofRight (.name))
        |> .with (Sql.ofLeft (.taken)))
```

`a.join b on` is each row of `a` with each row of `b` that goes with it. The condition is not written again: it is the link's. `Shop.mechanicOf.toTarget` goes from the job to the mechanic it refers to, and `.fromTarget` goes the other way. To narrow either side, put its `.whereIs` on that side's query before joining.

A row of the join is a `Sql.Joined Job Mechanic`, so a column needs its side: `Sql.ofLeft (.bike)` is the job's, `Sql.ofRight (.name)` the mechanic's. `.select` picks the columns to answer. It takes a `Sql.Choice`, which is written like a table's shape: the function that builds the answer, then one `.with` for each value. Without a `select` the answer is the pairs, with `.left` and `.right`.

A job with no mechanic is in no row of this join, as in SQL. `leftJoin` keeps it, with `None` on the right, and `Sql.ifAny (.name)` is then the name as an `Option`.

<!-- snippet: workshop-mechanics.sw#groups -->
```stitchwort
--| What each owner has paid in all, in pence, the most first.
def spent: Sql.Ordered Shop (Sql.Group Text Int) (Sql.Group Text Int) :=
  Charges.table.all.join Jobs.table.all Shop.chargeOf.toTarget
    |> .groupBy (Sql.ofRight (.owner)) (Sql.ofLeft (.pence)).sumOrZero
    |> .ordered Sql.byTotal.descending
    |> .thenBy Sql.byKey.byCodePoint.ascending
```

`groupBy` takes the column to group by and the total to take of each group. The total can be `Sql.count` or a column's `.sum`, `.sumOrZero`, `.least` or `.greatest` (of moments, the earliest and the latest). A row of the answer is a `Sql.Group`, with a `key` and a `total`, and `Sql.byKey` and `Sql.byTotal` put the groups in order. Text has to say which order it means: `byCodePoint` is the only one there is, and it puts capitals before small letters. On one table there are no sides, and the column is `Sql.the (.pence)`, as in `takings`.

Both queries run on the model like any other:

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

The pipes cover selects of one table, joins of two, groups and totals. They don't cover everything SQL can say: a join of three tables, say, or a window function. For those, write the SQL:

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

On a database the text is what runs. The model can't run SQL, so `meaning` gives it a function to answer with instead: what you say the text means. Tests and theorems use the function.

Without `meaning` the text can still be fetched, and a database answers it. On the model the fetch fails and says which text has no meaning. A theorem stated with `Sql.keeps` then can't be proved of any handler that may get to that fetch: what is left to prove is `Sql.NeedsMeaning "select …"`, which has no proof. Give the text a meaning and the theorem is about the rows it gives.

## What is trusted

`stitchwort audit` lists what a program's facts rest on ([chapter 10](10-proofs.md)):

<!-- output: audit workshop.sw --no-search -->
```
✓ everyRequestKeepsCharged
    rests on the meaning `latest` (workshop.sw:203) gives to the text `latestText`, which nothing checks against the text
✓ everyMixtureKeepsCharged
    rests on the meaning `latest` (workshop.sw:203) gives to the text `latestText`, which nothing checks against the text
What `main` trusts beyond the kernel (each explained by `--trust`):
  it may not end: the type of `main` says `Partial`, so nothing shows that it does
  outside itself, it can do 17 things:
    IO.print, clock.now, clock.elapsed, clock.pause, env.get, entropy.bytes, net.listen, net.accept,
    net.connect, net.receive, net.send, net.finish, net.close, net.stopListening, stop.heed,
    stop.doing, stop.asked
  67 definitions run as the runtime's own code, not as written:
    Bytes.append, Bytes.concat, Bytes.decEq, Bytes.drop, Bytes.find, Bytes.get, Bytes.length,
    Bytes.slice, Bytes.startsWith, Bytes.take, Bytes.toText, Bytes.toTextLossy, Bytes.uncons,
    Crypto.hmacSha256, Crypto.pbkdf2HmacSha256, Crypto.sameBytes, Crypto.sha256, Crypto.xor,
    Effect.bind, Effect.bindD, Effect.foldComp, Effect.foldD, Effect.lift, Effect.mapSig, Effect.now,
    Effect.pfix, Effect.runPure, Effect.translate, Int.add, Int.compare, Int.decEq, Int.div, Int.leq,
    Int.less, Int.modNat, Int.mul, Int.natAbs, Int.neg, Int.sub, Int.toNatChecked, Int.toText,
    Nat.add, Nat.divFuel, Nat.equal, Nat.leq, Nat.mul, Nat.sub, Nat.toInt, Nat.toText, Text.append,
    Text.compare, Text.concat, Text.contains, Text.decEq, Text.drop, Text.fromList, Text.isEmpty,
    Text.join, Text.length, Text.repeat, Text.splitList, Text.take, Text.toInt, Text.toList,
    Text.toNat, Text.trim, Text.utf8
  1 meaning given to SQL text, which nothing checks against the text:
    latest
audited 7 theorems and 7 generated lemmas: 0 failed, 0 with warnings, 14 passed
```

The last list is the one this chapter adds. Nothing checks `latest`'s function against its text, so a theorem that leans on it holds on a database only as far as the two agree; `audit` names each such meaning, and names it again under any theorem that rests on it. `everyRequestKeepsCharged` is one, and so is `everyMixtureKeepsCharged`, which is built on it: they are about every route of `respond`, and on the model the route `/owners/latest` is answered by that function. Here the route only reads, so the rule would survive a wrong meaning; `audit` doesn't look that far, and says what the theorem's statement mentions.

What else stands between the theorem and the real service is not in the list, because it is the library's and not this program's. The model says what each statement the pipes build means; that PostgreSQL agrees is tested, not proved, by running generated statements on both and comparing (`task test:postgres`). And there is how requests share the database:

- **One at a time.** `everyMixtureKeepsCharged` takes the statements and transactions of all the requests to run one after another. The library makes each of them a serializable transaction, and PostgreSQL promises that those have the effect of "running them one at a time in some order" ([Transaction Isolation](https://www.postgresql.org/docs/current/transaction-iso.html)).
- **Each request's own in its order.** The theorem also takes that order to have the things one request does in the order it did them. PostgreSQL's documentation doesn't say this in so many words. It does say that a transaction sees the data committed before it began, so a request finds what it saved earlier. We believe the rest, for a single server, from how PostgreSQL finds conflicts; it would not be so for reads sent to a replica.
- **One order of rows in a transaction.** Without an `order by`, PostgreSQL may give the same rows in another order each time. The model gives them in one order throughout a transaction. A handler that reads the same rows twice in one transaction, and minds if their order differs, isn't covered. Between two statements outside a transaction nothing is assumed.
- **A made number is new.** PostgreSQL counts, and doesn't look at the rows. If somebody has put a row in with a number written by hand, a booking that comes to that number is refused as `Taken`, which on the model never happens to it.

Six things are outside the theorems altogether. One is code that catches a `Fail` from the database and goes on, unless its theorem is stated with `Sql.keepsThroughFailures`, as said [above](#a-rule-about-every-request). One is other programs: anything else that writes these tables, a migration or an `update` typed by hand included, has to keep the rule as well. One is a read or a write not made with the library's functions: `Sql.Reading`, `Sql.Write` and `Sql.Add` are records, and in one put together by hand nothing checks that the SQL does what the meaning beside it says. One is SQL text with no `meaning`, in a theorem stated on the model itself, with `Sql.onModel`: there the fetch fails and the theorem says nothing of what the handler does with a database's rows, where `Sql.keeps` would have refused it. One is a handler of your own for `Sql` that keeps back the `Unmeant` mark by which `Sql.keeps` learns of such a text. And one is what the database held before the service started.

## What isn't there

- No time zones. A column holds text, whole numbers, truth values, moments (`timestamptz`, an `Instant`) or days (`date`, a `Date`), of the years 1 to 9999 and in UTC, and nothing else: no decimals, no `uuid`, no `json`, and no `timestamp` without a zone, which doesn't say what moment it is. `schema` leaves a column of another type out of the schema file and says so. The service can then neither read nor write it. If the column must be given (its own `not null`, or its domain's) and has no default, no row could be added to its table: `schema` still writes the file, but fails and says why, and the service refuses to start.
- No warning for a handler that reads and writes outside a transaction, unless a theorem about it is stated with `Sql.keeps` ([Handlers](#handlers)).
- No join of more than two tables with the pipes: write the SQL.
- No count of the rows an update or a delete changed, only whether there were any (`setExisting`, `deleteExisting`). For the number, ask for `.total Sql.count` first, in the same transaction.
- No TLS, as said above.
- One connection, and one request at a time, as in chapters 12 and 13.
- A made number is all an add answers, and one add makes one number. Two rows that each need a made number are two adds in one `Sql.transaction`.
- Migrations are not applied at the start, and `Sql.Migrate.command` signs in without a password. For a server that wants one, write the few lines round `Sql.Migrate.files` and `Sql.Migrate.apply` with your own settings.
