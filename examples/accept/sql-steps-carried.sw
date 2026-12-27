-- Each way to carry what was proved of a handler, or of a part of one, to where
-- the service needs it: through what a route writes from its answer (`mapAnswer`,
-- `keepsMapAnswer`), and into a row with more abilities than the part performs.
-- http-endpoint-rule.sw is a whole service. (SW-8745, SW-8746, SW-8788)
import Std (Clock, Empty, Fail, Http, Instant, List, Nat, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Client, Endpoint, Hole, Origin, Path, Problem, Request, Response, Route)
import Std.Http.Method (Post)

@[sql]
type Job = { id: Nat, name: Text }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def Desk.book: Endpoint Nat Text := Endpoint.on Post (Path.from "jobs" |> .hole (Hole.nat "id")) Text
def Desk.stamp: Endpoint Nat Text := Endpoint.on Post (Path.from "stamps" |> .hole (Hole.nat "id")) Text

def booked (id: Nat): {Sql Shop, Fail, Throw ApiError} Text := match (Jobs.table.insert { id, name = "a" }).save with
  | Ok _ => "ok"
  | Err _ => "no"

def respond (request: Request): {Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.serving Desk.book booked] request

theorem every ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (request: Request)
    (before: rule shop) (books: ∀ (id: Nat) => Sql.keeps rule shop way (Sql.outcome (() => booked id))):
    Sql.keeps rule shop way (Sql.outcome (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcome (() => answer ())))
    (error => before)
    (Route.handles (id => Sql.keepsMapAnswer (books id)), ())

def stamped (id: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Text :=
  match (Jobs.table.insert { id, name = "${Clock.now ()}" }).save with
    | Ok _ => "ok"
    | Err _ => "no"

def respondAt (request: Request): {Clock, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.serving Desk.stamp stamped, Route.serving Desk.book booked] request

theorem everyAt ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (request: Request) (before: rule shop)
    (stamps: ∀ (id: Nat) => Sql.keeps rule shop way (Sql.outcomeAt now (() => stamped id)))
    (books: ∀ (id: Nat) => Sql.keeps rule shop way (Sql.outcome (() => booked id))):
    Sql.keeps rule shop way (Sql.outcomeAt now (() => respondAt request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeAt now (() => answer ())))
    (error => before)
    (
      Route.handles (id => Sql.keepsMapAnswerAt (stamps id)),
      Route.handles (id => Sql.keepsMapAnswerAt (Sql.keepsWithClock (books id))),
      ()
    )

def timely (job: Job): {Clock, Sql Shop, Fail} () :=
  match (Jobs.table.insert { job | name = "${Clock.now ()}" }).save with | Ok _ | Err _ => ()

def quiet (job: Job): {Sql Shop, Fail} () := match (Jobs.table.insert job).save with | Ok _ | Err _ => ()

theorem timelyCalling ∀ [r: Type] (rule: Shop → Prop) (job: Job)
    (steps: Sql.StepsWithClock [r := r] rule (() => timely job)):
    Sql.StepsCalling [r := r] rule (() => timely job) :=
  Sql.StepsCalling.noCallsOrThrow steps

theorem quietWorking ∀ (rule: Shop → Prop) (job: Job)
    (steps: Sql.Steps [r := Empty] rule (() => quiet job)):
    Sql.WorkerSteps rule (() => quiet job) :=
  Sql.WorkerSteps.onlySql steps

theorem quietWithClock ∀ [r: Type] (rule: Shop → Prop) (job: Job)
    (steps: Sql.Steps [r := r] rule (() => quiet job)):
    Sql.StepsWithClock [r := r] rule (() => quiet job) :=
  Sql.StepsWithClock.onlySql steps

theorem mapped ∀ (rule: Shop → Prop) (id: Nat)
    (steps: Sql.Steps rule (() => booked id)):
    Sql.Steps rule (() => Desk.book.write (booked id)) :=
  Sql.Steps.mapAnswer steps

theorem mappedAt ∀ (rule: Shop → Prop) (id: Nat)
    (steps: Sql.StepsWithClock rule (() => stamped id)):
    Sql.StepsWithClock rule (() => Desk.stamp.write (stamped id)) :=
  Sql.StepsWithClock.mapAnswer steps

--| Decides in a transaction, at a time that it is given.
def reservedAt (id: Nat) (now: Instant): {Sql Shop, Fail, Throw ApiError} Text := Sql.transaction (() =>
  if Jobs.table.all.fetch.length ≥ 8 then "full"
  else
    match (Jobs.table.insert { id, name = "${now}" }).save with
      | Ok _ => "ok"
      | Err _ => "no")

--| Asks the time itself, and ends with its transaction.
def reserved (id: Nat): {Clock, Sql Shop, Fail, Throw ApiError} Text := reservedAt id (Clock.now ())

--| In a service where another handler calls, from what is proved of its transaction.
theorem reservedCalling ∀ (rule: Shop → Prop) (shop: Shop) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (id: Nat) (kept: Sql.keeps rule shop way (Sql.outcome (() => reservedAt id now))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => reserved id)) :=
  Sql.keepsAtWithCalls (Sql.keepsWithClock kept)

def named (id: Nat) (answer: Result Text Problem): {Sql Shop, Fail, Throw ApiError} Text := match answer with
  | Ok name => booked id ++ name
  | Err _ => "nobody answered"

--| Calls, and reads no clock.
def asked (api: Origin) (id: Nat): {Client, Sql Shop, Fail, Throw ApiError} Text := named id (Desk.book.call api id)

def respondCalling (api: Origin) (request: Request): {Client, Sql Shop, Fail, Throw ApiError} Response :=
  Http.Routes.respond [Route.serving Desk.stamp (id => asked api id), Route.serving Desk.book booked] request

theorem everyCalling ∀ (rule: Shop → Prop) (api: Origin) (shop: Shop) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (request: Request) (before: rule shop)
    (asks: ∀ (id: Nat) => Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => asked api id)))
    (books: ∀ (id: Nat) => Sql.keeps rule shop way (Sql.outcome (() => booked id))):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => respondCalling api request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeCallingNoClock now answers answer))
    (error => before)
    (
      Route.handles (id => Sql.keepsMapAnswerCallingNoClock (asks id)),
      Route.handles (id => Sql.keepsMapAnswerCallingNoClock (Sql.keepsWithCallsNoClock (books id))),
      ()
    )
