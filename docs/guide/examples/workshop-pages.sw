-- Chapter 14: a long list of the workshop's jobs, a page at a time, with
-- filters that a request may leave out and a link to the next page.
import Std (Bool, Date, Fail, Http, Instant, List, Nat, Option, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Response, Status)
import Std.Sql.Way (Kept)

@[sql]
type Job = { id: Nat, bike: Text, owner: Text, booked: Instant }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id

-- begin query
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
-- end query

-- begin handler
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
-- end handler

-- begin tests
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
-- end tests
