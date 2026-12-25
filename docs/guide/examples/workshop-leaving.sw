-- Chapter 14: a mechanic leaves the workshop, a delete from its route to its
-- answer. Chapter 15: a handler with four outcomes, proved to keep a rule by
-- naming what it decides. Only the tables these need are here.
import Std (Bool, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Post)
import Std.Sql.Clash (NoSuchRow, StillUsed)
import Std.Sql.Way (Kept)

@[sql]
type Mechanic = { id: Nat, name: Text }

@[sql]
type Job = { id: Nat, bike: Text, done: Bool, mechanic: Option Nat }

type Shop = { mechanics: List Mechanic, jobs: List Job }

def Shop.mechanicOf: Sql.Link Shop Job Mechanic := Sql.link .jobs .mechanic (to := .mechanics) (key := .id)

def Mechanics.table: Sql.Table Shop Mechanic := Sql.table .mechanics (key := .id) |> .referredToBy Shop.mechanicOf

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .refersBy Shop.mechanicOf

-- begin leaving
def Paths.mechanic: Path Nat := Path.from "mechanics" |> .hole (Hole.nat "id")

--| Takes a mechanic off the list: 404 for no such mechanic, and 409 for one
--| whose name is on a job, since the job refers to the mechanic.
def left (id: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  match (Mechanics.table.deleteExisting .id (Sql.is id)).save with
    | Ok _ => Http.noContent
    | Err (NoSuchRow _) => Http.refuse Status.notFound "no_such_mechanic" "no mechanic has that number"
    | Err (StillUsed _ _ _) => Http.refuse Status.conflict "has_jobs" "that mechanic is on a job"
    | Err _ => Http.refuse Status.conflict "not_removed" "the mechanic could not be removed"
-- end leaving

-- begin finished-by
--| Marks a job done, and says who did it.
def signed (job mechanic: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to .done True, Sql.to .mechanic (Some mechanic)] .id (Sql.is job)

def finishedBy (job mechanic: Nat): {Sql Shop, Fail, Throw ApiError} Response :=
  Sql.transaction (busy := Http.busy) (() =>
    if !(Jobs.table.all |> .whereIs .id job).any.fetch then
      Http.refuse Status.notFound "no_such_job" "no job has that number"
    if !(Mechanics.table.all |> .whereIs .id mechanic).any.fetch then
      Http.refuse Status.notFound "no_such_mechanic" "no mechanic has that number"
    match (signed job mechanic).save with
      | Ok _ => Http.noContent
      | Err _ => Http.refuse Status.conflict "not_signed" "the job could not be signed")
-- end finished-by

def respond (request: Request): {Throw ApiError, Fail, Sql Shop} Response :=
  Http.Routes.respond
    [
      Route.on Delete Paths.mechanic left,
      Route.on Post
        (Path.from "jobs" |> .hole (Hole.nat "job") |> .at "signed" |> .hole (Hole.nat "mechanic"))
        ((job, mechanic) => finishedBy job mechanic)
    ]
    request

def shop: Shop := {
  mechanics = [{ id = 1, name = "mo" }, { id = 2, name = "sam" }],
  jobs = [{ id = 1, bike = "red tourer", done = False, mechanic = Some 2 }]
}

def statuses (requests: List Request): List Nat :=
  (Sql.onModel shop Kept (() => requests.map (request => (Http.answer respond request).status.code))).snd

-- begin leaving-test
test "a mechanic leaves once; one with a job stays" :=
  statuses ([1, 1, 2].map (id => Http.Test.to Delete Paths.mechanic id)) == [204, 404, 409]
-- end leaving-test

test "a job is signed by a mechanic there is" :=
  statuses [
    Http.Test.postText "/jobs/1/signed/1" "",
    Http.Test.postText "/jobs/9/signed/1" "",
    Http.Test.postText "/jobs/1/signed/9" ""
  ]
    == [204, 404, 404]

-- begin outcomes
--| Every finished job says who did it.
def Shop.Signed (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => job.done = True → job.mechanic ≠ None

--| What a saved write means, about the whole shop.
theorem signedKeeps ∀ (shop after: Shop) (job mechanic: Nat) (before: shop.Signed)
    (saved: (signed job mechanic).apply shop = Ok after):
    after.Signed :=
  rewrite (signed job mechanic).savedIs shop after saved then
    (each member wasDone =>
      match List.memMapIf _ _ _ each member with
        | (old, _, Inl (_, same)) => rewrite same then Option.someNotNone _
        | (old, there, Inr (_, same)) => rewrite same then before old there (rewrite <- same then wasDone))

--| The handler ends in four ways, and in each the rule is kept.
theorem finishedByKeeps ∀ (shop: Shop) (way: Sql.Way) (job mechanic: Nat) (before: shop.Signed):
    Sql.keeps Shop.Signed shop way (Sql.outcome (() => finishedBy job mechanic)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        let known := (Jobs.table.all |> .whereIs .id job).any.value shop
        let there := (Mechanics.table.all |> .whereIs .id mechanic).any.value shop
        let saving := (signed job mechanic).apply shop
        cases known, there, saving then byFacts [signedKeeps]
-- end outcomes
