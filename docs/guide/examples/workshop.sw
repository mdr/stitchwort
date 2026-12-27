-- Chapter 14: a bicycle workshop's service with a database. Its tables,
-- queries and writes, tested on a model with no database; its handlers
-- and routes. Chapter 15: a rule proved about every request.
import Std (
  Bool,
  Clock,
  Entropy,
  Env,
  Fail,
  Http,
  IO,
  Json,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  Void,
  auto,
  byDecision
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Get, Post)
import Std.Sql.Kind (TextKind, IntegerKind, BooleanKind)
import Std.Sql.Way (Kept, Reversed)

-- begin records
--| A bicycle left for repair. The database numbers the jobs.
@[sql]
type Job = { id: Nat, bike: Text, owner: Text, done: Bool }

--| What a finished job cost, in pence.
@[sql]
type Charge = { job: Nat, pence: Nat }

--| Everything the workshop's database holds: the model of it.
type Shop = { jobs: List Job, charges: List Charge }
-- end records

-- begin tables
--| A charge is for a job: `charges.job` refers to `jobs.id`.
def Shop.chargeOf: Sql.Link Shop Charge Job := Sql.link .charges .job (to := .jobs) (key := .id)

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id |> .referredToBy Shop.chargeOf

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job) |> .refersBy Shop.chargeOf
-- end tables

-- begin schema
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
-- end schema

-- begin queries
def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs .id id

--| An owner's jobs, the oldest first.
def jobsOf (owner: Text): Sql.Ordered Shop Job Job := Jobs.table.all |> .whereIs .owner owner |> .orderBy .id

--| Everything charged so far, in pence.
def takings: Sql.One Shop Int := Charges.table.all.total (Sql.the .pence).sumOrZero
-- end queries

-- begin more-queries
--| The charges of less than this.
def under (pence: Nat): Sql.Query Shop Charge := Charges.table.all |> .where .pence (Sql.lessThan pence)

--| The first few jobs by the bicycle's name.
def firstByBike (count: Nat): Sql.Ordered Shop Job Job :=
  Jobs.table.all |> .ordered (Sql.the .bike).byCodePoint.ascending |> .limit count

--| Finished jobs with no charge. There should be none.
def uncharged: Sql.Query Shop Job :=
  Jobs.table.all |> .whereIs .done True |> .whereNone Charges.table.all Shop.chargeOf.fromTarget
-- end more-queries

-- begin writes
--| Takes a bicycle in. The database gives the job its number.
def book (bike owner: Text): Sql.Add Shop := Jobs.table.add (id => { id, bike, owner, done = False })

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to .done True] .id (Sql.is id) |> .then (Charges.table.insert { job = id, pence })
-- end writes

-- begin model-tests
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
-- end model-tests

-- begin handlers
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
-- end handlers

-- begin text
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
-- end text

-- begin routes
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
-- end routes

-- begin served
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
-- end served

-- begin addressed
--| The request to finish the job of this number.
def finishing (id: Nat): {Fail} Request :=
  Http.Test.to Post (Paths.job |> .at "finish" |> .body Bill) (id, { pence = 4000 })

test "each unfinished job can be finished" := (served Kept ([1, 2, 3].map finishing)).snd.map .fst == [409, 200, 200]
-- end addressed

-- begin rule
--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id
-- end rule

-- begin writes-keep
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
-- end writes-keep

-- begin empty
--| A shop with no jobs has no finished job without a charge.
theorem emptyCharged: ({ jobs = [], charges = [] }: Shop).Charged := (j none => Void.impossible none)
-- end empty

-- begin at-start
--| What `main` asks before it serves is the right question: with no finished
--| job left uncharged, the rule holds.
theorem chargedAtStart ∀ (shop: Shop) (none: uncharged.any.value shop = False): shop.Charged := job there wasDone =>
  match found: shop.charges.any (Shop.chargeOf.fromTarget.matches job) with
    | True =>
      match (List.anyReads shop.charges _).forward found with
        | (charge, inCharges, its) => (charge, inCharges, Sql.matchesSound .id .job job charge its)
    | False => Void.impossible (uncharged.notAny none there (Sql.isFinds .done job wasDone, (rewrite found), ()))
-- end at-start

-- begin handlers-keep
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
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    let Some job := (jobById id).first.means way shop else before
    let Ok after := (finish id bill.pence.toNat).apply shop else before
    finishCharged shop after id bill.pence.toNat before auto
-- end handlers-keep

-- begin found
--| The job that `jobById` finds is one of the shop's, and has that number.
theorem jobFound ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (job: Job)
    (found: (jobById id).first.means way shop = Some job):
    job ∈ shop.jobs ∧ job.id = id :=
  Jobs.table.all.firstWhereIs .id id way shop job found
-- end found

--| Every charge that `under` finds is one of the shop's, and is under that.
theorem underFound ∀ (shop: Shop) (way: Sql.Way) (pence: Nat) (charge: Charge)
    (found: charge ∈ (under pence).reading.means way shop):
    charge ∈ shop.charges ∧ charge.pence < pence :=
  let among := (under pence).allowedFrom shop _ ((under pence).fetchAllowed way shop) charge found
  let (there, isUnder) := Charges.table.all.whereSound ((Sql.lessThan pence).on .pence) shop charge among
  (there, rewrite Sql.lessThanHoldsNat .pence pence charge at isUnder then isUnder)

-- begin every-request
--| Whatever is asked of the service, it keeps any rule that its two writing
--| handlers keep, with other requests using the database too. Proof idea: the
--| law of whole services (`Http.Routes.everyHandler`) asks one proof for each
--| route; a refusal, or a route that only reads, leaves the shop as it was.
theorem everyRequest ∀ [rule: Shop → Prop] (shop: Shop) (way: Sql.Way) (request: Request) (before: rule shop)
    (books: ∀ (booking: Booking) => Sql.keeps rule shop way (Sql.outcome (() => booked booking)))
    (finishes: ∀ (id: Nat) (bill: Bill) => Sql.keeps rule shop way (Sql.outcome (() => finished id bill))):
    Sql.keeps rule shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcome (() => answer ())))
    (error => before)
    (
      Route.handles books,
      Route.handles ((id, bill) => finishes id bill),
      Route.handles (owner => before),
      Route.fixedHandles before,
      Route.fixedHandles before,
      ()
    )

--| Whatever is asked, every finished job still has its charge.
theorem everyRequestKeepsCharged ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Charged):
    Sql.keeps Shop.Charged shop way (Sql.outcome (() => respond request)) :=
  everyRequest shop way request before
    (books := booking => bookedKeeps shop way booking before)
    (finishes := id bill => finishedKeeps shop way id bill before)
-- end every-request

-- begin every-mixture
--| However many requests come, and however the things they do to the
--| database fall between one another, every finished job has its charge.
theorem everyMixtureKeepsCharged ∀ (shop: Shop) (turns: List (Sql.Turn Request)) (before: shop.Charged):
    (Sql.mixed (request => Sql.outcome (() => respond request)) shop turns).now.Charged :=
  Sql.everyMixtureKeeps Shop.Charged _ shop turns (request way now => everyRequestKeepsCharged now way request) before
-- end every-mixture

-- begin second-rule
--| Every charge is for a job that is finished.
def Shop.Fair (shop: Shop): Prop := ∀ (c ∈ shop.charges) => ∃ (j ∈ shop.jobs) => j.id = c.job ∧ j.done = True
-- end second-rule

--| Finishing keeps it, for a job there is: marking loses no job, and undoes
--| no `done`.
theorem finishFair ∀ (shop after: Shop) (id pence: Nat) (job: Job) (before: shop.Fair)
    (there: job ∈ shop.jobs ∧ job.id = id)
    (done: (finish id pence).apply shop = Ok after):
    after.Fair :=
  let asked := ((Sql.is id).on .id: Sql.Condition Job)
  let mark := (j: Job) => if asked.holds j then { j | done = True } else j
  rewrite (finish id pence).savedIs shop after done then
    (charge member =>
      match member with
        | Inl isNew =>
          let marked: mark job = { job | done = True } := rewrite Sql.isFinds .id job there.right
          (mark job, List.memMap _ job there.left mark, rewrite marked, <- isNew then (there.right, byComputing))
        | Inr old =>
          match before charge old with
            | (j, inJobs, isIts, wasDone) => (
              mark j,
              List.memMap _ j inJobs mark,
              match asked.holds j with
                | True => (isIts, byComputing)
                | False => (isIts, wasDone)
            ))

theorem bookFair ∀ (shop after: Shop) (bike owner: Text) (id: Nat)
    (before: shop.Fair) (done: (book bike owner).Allows shop (Ok (id, after))):
    after.Fair :=
  (rewrite (book bike owner).savedIs shop id after done then
    (charge member => match before charge member with | (j, inJobs, its) => (j, Inr inJobs, its)))

theorem bookedFair ∀ (shop: Shop) (way: Sql.Way) (booking: Booking) (before: shop.Fair):
    Sql.keeps Shop.Fair shop way (Sql.outcome (() => booked booking)) :=
  match ran: (book booking.bike booking.owner).onModel way shop with
    | Ok (id, after) =>
      bookFair shop after booking.bike booking.owner id before (Sql.Add.onModelSaved _ way shop after id ran)
    | Err clash => before

theorem finishedFair ∀ (shop: Shop) (way: Sql.Way) (id: Nat) (bill: Bill) (before: shop.Fair):
    Sql.keeps Shop.Fair shop way (Sql.outcome (() => finished id bill)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (jobById id).first.means way shop with
      | None => before
      | Some job =>
        match saved: (finish id bill.pence.toNat).apply shop with
          | Err _ => before
          | Ok after => finishFair shop after id bill.pence.toNat job before (jobFound shop way id job found) saved

-- begin second-rule-kept
--| Whatever is asked, every charge is still for a finished job.
theorem everyRequestKeepsFair ∀ (shop: Shop) (way: Sql.Way) (request: Request) (before: shop.Fair):
    Sql.keeps Shop.Fair shop way (Sql.outcome (() => respond request)) :=
  everyRequest shop way request before
    (books := booking => bookedFair shop way booking before)
    (finishes := id bill => finishedFair shop way id bill before)
-- end second-rule-kept

-- begin answers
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
  let (closed, same) := Sql.Closed.aroundIs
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
-- end answers

-- begin look-first
--| The jobs of a bicycle that aren't done.
def waitingFor (bike: Text): Sql.Query Shop Job := Jobs.table.all |> .whereIs .bike bike |> .whereIs .done False

--| Books a bicycle in, unless it is in already.
def bookedOnce (booking: Booking): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if (waitingFor booking.bike).any.fetch then Http.refuse Status.conflict "already_in" "that bicycle is here already"
    booked booking)

--| No bicycle has two jobs waiting.
def Shop.Once (shop: Shop): Prop := ∀ (a b ∈ shop.jobs) => a.done = False → b.done = False → a.bike = b.bike → a = b
-- end look-first

-- begin look-first-keeps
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
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match none: (waitingFor booking.bike).any.value shop with
      | True => before
      | False =>
        match ran: (book booking.bike booking.owner).onModel way shop with
          | Ok (id, after) =>
            bookOnce shop after booking.bike booking.owner id before none (Sql.Add.onModelSaved _ way shop after id ran)
          | Err clash => before
-- end look-first-keeps

-- begin settings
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
-- end settings

-- begin main
--| What the check of the database noted on connecting: before the first
--| request is taken, and whatever is new when it connects again.
def noted (notes: List Text): {IO} () := notes.forEach (note => IO.printError "the database: ${note}")

@[allow "split-transaction"] -- every write keeps the rule, whatever this found
def main (): {IO, Fail, Partial} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      Env.real (() =>
        let settings := Settings.read ()
        Sql.overPostgres settings.database Schema.current (tables := Tables.all) (notes := noted) (() =>
          if uncharged.any.fetch then Fail.fail "a finished job has no charge: put that right first"
          Http.serveWith (port := settings.port) (request => respond request))))))
-- end main
