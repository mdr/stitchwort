-- The race's handlers and routes. They perform `Sql Event` and don't say
-- which database: a test answers them with the model, `main` with
-- PostgreSQL.
namespace Race
import Std (Clock, Fail, Http, Json, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Get, Post)
import Std.Sql.Clash (Missing, Taken)

@[json]
type NewClub = { name: Text }

@[json]
type Entry = {
  bib: SafeNat,
  name: Text,
  club: Option SafeNat,
  category: Option Text
}

--| The category entered in, `open` when none is said.
def Entry.chosen (entry: Entry): Text := entry.category.getOr "open"

@[json]
type Arrival = { seconds: SafeNat }

--| A runner as the service shows one.
@[json]
type Shown = {
  @[json.digits] id: Nat,
  @[json.digits] bib: Nat,
  name: Text,
  category: Text
}

--| How many runners a club entered; no `club` for the runners of none.
@[json]
type Entered = { @[json.digits] club: Option Nat, @[json.digits] runners: Nat }

def clubAdded (new: NewClub): {Sql Event, Fail, Throw ApiError} Response := match (found new.name).save with
  | Ok id => Http.created [codec := Json.digits] id
  | Err _ => Http.refuse Status.conflict "name_taken" "another club has that name"

def runnerAdded (entry: Entry): {Sql Event, Fail, Throw ApiError} Response :=
  match (enter entry.bib.toNat entry.name (entry.club.map .toNat) entry.chosen).save with
    | Ok id => Http.created [codec := Json.digits] id
    | Err (Taken _) => Http.refuse Status.conflict "bib_taken" "another runner has that bib"
    | Err (Missing _ _ _) => Http.refuse Status.unprocessable "no_such_club" "no club has that number"
    | Err _ => Http.refuse Status.unprocessable "not_entered" "the runner could not be entered"

def listed (club: Option Nat): {Sql Event, Fail} Response :=
  Http.ok
    ((entered club).fetch.map (runner =>
      ({ id = runner.id, bib = runner.bib, name = runner.name, category = runner.category }: Shown)))

def noSuchRunner: {Throw ApiError} a := Http.refuse Status.notFound "no_such_runner" "no runner has that number"

--| Reads the runner, decides, and records the finish, as one transaction:
--| a runner who has withdrawn can't finish. They crossed the line when the
--| request came, also if the transaction has to run again.
def finished (id: Nat) (arrival: Arrival): {Clock, Sql Event, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (() =>
    match (runnerById id).first.fetch with
      | None => noSuchRunner
      | Some runner =>
        if runner.withdrawn then Http.refuse Status.conflict "withdrawn" "that runner has withdrawn"
        else
          match (record id arrival.seconds.toNat now).save with
            | Ok _ => Http.noContent
            | Err _ => Http.refuse Status.conflict "already_finished" "that runner has finished already")

--| A runner who has finished can't withdraw.
def withdrawn (id: Nat): {Sql Event, Fail, Throw ApiError} Response := Sql.transaction (() =>
  match (finishOf id).first.fetch with
    | Some _ => Http.refuse Status.conflict "already_finished" "that runner has finished already"
    | None =>
      match (runnerById id).first.fetch with
        | None => noSuchRunner
        | Some _ =>
          match (withdraw id).save with
            | Ok _ => Http.noContent
            | Err _ => Http.refuse Status.conflict "not_withdrawn" "the runner could not be withdrawn")

--| The database refuses to delete a runner who has a finish.
def removed (id: Nat): {Sql Event, Fail, Throw ApiError} Response := match (remove id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "has_finished" "a runner in the results can't be removed"

def placings: {Sql Event, Fail} Response := Http.ok results.fetch

def clubTotals: {Sql Event, Fail} Response :=
  Http.ok (perClub.fetch.map (group => ({ club = group.key, runners = group.total }: Entered)))

def Paths.runner: Path Nat := Path.from "runners" |> .hole (Hole.nat "id")

def respond (request: Request): {Throw ApiError, Fail, Clock, Sql Event} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "clubs" |> .body NewClub) clubAdded,
      Route.on Post (Path.from "runners" |> .body Entry) runnerAdded,
      Route.on Get (Path.from "runners" |> .query (Hole.nat "club")) listed,
      Route.on Delete Paths.runner removed,
      Route.on Post (Paths.runner |> .at "finish" |> .body Arrival) ((id, arrival) => finished id arrival),
      Route.on Post (Paths.runner |> .at "withdraw") withdrawn,
      Route.fixed Get (Path.from "results") (() => placings),
      Route.fixed Get (Path.from "clubs" |> .at "runners") (() => clubTotals)
    ]
    request
