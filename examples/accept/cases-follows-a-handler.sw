-- A handler too much for the tries of `cases` that look inside its queries: they
-- take all the steps there are. The proof is found by following the program, once
-- the declaration has failed otherwise. (docs/syntax.md, "cases".)
import Std (Bool, Date, Fail, Http, List, Nat, Option, Secret, Sql, Text, Throw)
import Std.Http (ApiError, Request)

@[sql]
type Owner = { id: Nat, name: Text, token: Text }

@[sql]
type Job = {
  id: Nat,
  bike: Nat,
  customer: Text,
  phone: Text,
  starts: Date,
  ends: Date,
  over: Bool
}

type Shown = {
  number: Nat,
  bike: Nat,
  customer: Text,
  phone: Text,
  from: Date,
  to: Date,
  over: Bool
}

def Job.shown (job: Job): Shown := {
  number = job.id,
  bike = job.bike,
  customer = job.customer,
  phone = job.phone,
  from = job.starts,
  to = job.ends,
  over = job.over
}

@[sql]
type Bike = { id: Nat, name: Text }

type Shop = { owners: List Owner, bikes: List Bike, jobs: List Job }

def Bikes.table: Sql.Table Shop Bike := Sql.table .bikes (key := .id)

def Shop.bikeOf: Sql.Link Shop Job Bike := Sql.link .jobs .bike (to := .bikes) (key := .id)

def Owners.table: Sql.Table Shop Owner := Sql.table .owners (key := .id) |> .withMade .id |> .withUnique .token

def Jobs.table: Sql.Table Shop Job :=
  Sql.table .jobs (key := .id)
    |> .withMade .id
    |> .refersBy Shop.bikeOf
    |> .withCheck "in_order" (job => job.starts ≤ job.ends)

def ownerBy (token: Secret): Sql.Query Shop Owner := Owners.table.all |> .whereIs .token token.reveal

def newest: Sql.Ordered Shop Job Job := Jobs.table.all |> .ordered (Sql.descending .id)

type Page = { jobs: List Shown, next: Option Text }

def listed (after: Option Text) (owner: Owner): {Sql Shop, Fail, Throw ApiError} Page :=
  let Some rest := newest.afterGiven after
    else Http.refuse Http.Status.unprocessable "bad_after" "not a place in this list"
  let found := (rest.limit 21).fetch
  let page := found.take 20
  let next := match page.last with
    | Some last if found.length > 20 => Some (newest.cursor last)
    | _ => None
  { jobs = page.map .shown, next }

def signedIn (request: Request) (handler: Owner → {Sql Shop, Fail, Throw ApiError} a):
    {Sql Shop, Fail, Throw ApiError} a :=
  Sql.transaction (busy := Http.busy) (() =>
    let owner := request.bearer.flatMap (token => (ownerBy token).first.fetch)
    handler (owner.orThrow request.notSignedIn))

theorem listedReads ∀ (request: Request) (after: Option Text): Sql.OnlyReads (() => signedIn request (listed after)) :=
  rule => cases then Sql.Steps.transaction cases
