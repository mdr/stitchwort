-- Chapter 16: the last place on a course, paid for through somebody else's API.
-- A place is held in a transaction, a payment is asked for, and the address where
-- the guest pays is written down. The rule, that the course is never overfull,
-- is proved of every request, whatever the API answers.
import Std (Clock, Duration, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw)
import Std.Http (ApiError, Client, Hole, Origin, Path, Problem, Request, Response, Route, Status, Unanswered)
import Std.Http.Method (Get, Post)

-- begin tables
--| A place on the course. `pay` is where its guest pays, once we know it.
@[sql]
type Place = { id: Nat, guest: Text, pay: Option Text }

type Course = { places: List Place }

def Places.table: Sql.Table Course Place := Sql.table .places (key := .id) |> .withMade .id

--| How many wheels the pottery has.
def wheels: Nat := 2

def taken: Sql.One Course Nat := Places.table.all.total Sql.count

def holding (guest: Text): Sql.Add Course := Places.table.add (id => { id, guest, pay = None })

--| Writes down where a guest pays.
def paidAt (id: Nat) (address: Text): Sql.Write Course := Places.table.set [Sql.to .pay (Some address)] .id (Sql.is id)
-- end tables

-- begin api
@[json]
type NewPayment = { @[json.digits] amount: Nat, reference: Text }

@[json]
type Payment = { id: Text, address: Text }

--| Asks for a payment. However often it is asked for a place, it is one payment: the key is the same each time.
def ask (api: Origin) (id: Nat): {Client} Result Payment Problem :=
  Client.call Post api
    (Path.from "payments" |> .body NewPayment)
    { amount = 3500, reference = "${id}" }
    Payment
    (within := Duration.ofSeconds 3)
    (headers := [("idempotency-key", "pottery-place-${id}")])
-- end api

-- begin handler
@[json]
type NewPlace = { guest: Text }

@[json]
type ToPay = { @[json.digits] place: Nat, pay: Text }

--| Holds a place, if there is one: the count and the insert are one transaction.
def held (guest: Text): {Sql Course, Fail, Throw ApiError} Nat := Sql.transaction (busy := Http.busy) (() =>
  if taken.fetch ≥ wheels then Http.refuse Status.conflict "full" "no place is free"
  match (holding guest).save with
    | Ok id => id
    | Err _ => Http.refuse Status.conflict "not_held" "the place could not be held")

--| Writes down where the guest pays, and answers it.
def linked (id: Nat) (answer: Result Payment Problem): {Sql Course, Fail, Throw ApiError} Response := match answer with
  | Err _ => Http.refuse Status.serviceUnavailable "no_payment" "your place ${id} is held, but can't be paid for yet"
  | Ok payment =>
    match (paidAt id payment.address).save with
      | Ok _ => Http.ok { place = id, pay = payment.address }
      | Err clash => Fail.fail "place ${id}: the address wasn't saved: ${clash}"

--| Asks for the payment of a place, and writes down where.
@[allow "unused-ability"] -- the clock is in the row of the law that `asked` is proved with
def asked (api: Origin) (id: Nat): {Client, Clock, Sql Course, Fail, Throw ApiError} Response := linked id (ask api id)

--| Holds a place, asks for the payment, and writes down where to pay.
@[allow "split-transaction"] -- a call can't be in a transaction, and the second write takes no place
def booked (api: Origin) (new: NewPlace): {Client, Clock, Sql Course, Fail, Throw ApiError} Response :=
  asked api (held new.guest)
-- end handler

-- begin service
def shown (id: Nat): {Sql Course, Fail, Throw ApiError} Response :=
  match (Places.table.all |> .whereIs .id id).first.fetch with
    | Some { pay = Some pay, .. } => Http.ok { place = id, pay }
    | _ => Http.refuse Status.notFound "no_address" "no place with that number has an address to pay at"

def respond (api: Origin) (request: Request): {Client, Clock, Sql Course, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "places" |> .body NewPlace) (booked api),
      Route.on Get (Path.from "places" |> .hole (Hole.nat "id")) shown
    ]
    request
-- end service

-- begin tests
def noon: Instant := Instant.ofSeconds 1798286400

def api: Origin := Origin.of "http://payments.internal"

def booking (guest: Text): Request := Http.Test.postText "/places" "{\"guest\":\"${guest}\"}"

--| The API's answer, copied from its manual.
def paying: Client.Answers := _ _ =>
  Ok (Http.okText "application/json" "{\"id\":\"pay_7\",\"address\":\"https://pay.example/7\"}")

def silent: Client.Answers := _ _ => Err (Unanswered.NoAnswer "nothing in 3 s")

--| One place of the two is taken.
def nearlyFull: Course := { places = [{ id = 1, guest = "Ada", pay = Some "https://pay.example/1" }] }

def full: Course := { places = [{ id = 2, guest = "Bob", pay = None }, ..nearlyFull.places] }

--| The course after the request, and the answer's status.
def after (course: Course) (answers: Client.Answers) (request: Request): (Course, Nat) :=
  let (left, answer) := Sql.onModel course Sql.Way.Kept (() =>
    Clock.fixed noon (() => Client.given answers (() => Http.answer (respond api) request)))
  (left, answer.status.code)

test "the last place is held, and has its address" :=
  let (course, status) := after nearlyFull paying (booking "Bob")
  status == 200 ∧ course.places.map .pay == [Some "https://pay.example/7", Some "https://pay.example/1"]

test "no answer from the API: the place stays held, with no address yet" :=
  let (course, status) := after nearlyFull silent (booking "Bob")
  status == 503 ∧ course.places.map .guest == ["Bob", "Ada"]

test "a full course is refused" := after full paying (booking "Cy") == (full, 409)

test "two guests want the last place at once: one has it, in every order" :=
  let serve := (guest: Text) => Sql.outcomeCalling noon paying (() => booked api { guest })
  Sql.everyOrder serve nearlyFull ["Bob", "Cy"] |> .all (.now.places.length == 2)
-- end tests

-- begin rule
--| No more places are held than there are wheels.
def Course.Fits (course: Course): Prop := course.places.length ≤ wheels

--| One more place fits where the count was below the wheels.
theorem holdingFits ∀ (course after: Course) (guest: Text) (id: Nat)
    (free: (taken.value course ≥ wheels) = False) (done: (holding guest).Allows course (Ok (id, after))):
    after.Fits :=
  rewrite (holding guest).savedIs course id after done then arithmetic

--| An address changes nothing about how many places are held, whatever state it is saved in.
theorem paidAtFits ∀ (id: Nat) (address: Text): (paidAt id address).Keeps Course.Fits := course after before done =>
  rewrite (paidAt id address).savedIs course after done then arithmetic [List.lengthMap course.places _]
-- end rule

-- begin held-gives
--| Holding a place keeps the rule, from the course that was counted.
theorem heldGives ∀ (course: Course) (way: Sql.Way) (guest: Text) (before: course.Fits):
    Sql.keepsGiving Course.Fits (_ => Unit) course way (Sql.outcome (() => held guest)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match free: taken.value course ≥ wheels with
      | True => before
      | False =>
        match ran: (holding guest).onModel way.asked course with
          | Err _ => before
          | Ok (id, after) =>
            (holdingFits course after guest id free (Sql.Add.onModelSaved _ _ course after id ran), ())
-- end held-gives

-- begin asked-steps
--| What comes after it keeps the rule, from any course that does.
theorem askedSteps ∀ (api: Origin) (id: Nat): Sql.StepsCalling Course.Fits (() => asked api id) :=
  Sql.StepsCalling.call [call := () => ask api id] [next := linked id] (match
    | Err _ => _ _ => .impossible
    | Ok payment => _ _ now kept =>
      (paidAtFits id payment.address).step kept (saved := byComputing) (refused := _ => .impossible))
-- end asked-steps

-- begin booked-keeps
theorem bookedKeeps ∀ (api: Origin) (new: NewPlace) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => booked api new)) :=
  Sql.keepsThenCalling [next := asked api] (heldGives course way new.guest before) (id _ => askedSteps api id)
-- end booked-keeps

-- begin every-request
theorem shownReads ∀ (id: Nat): Sql.OnlyReads (() => shown id) := rule => cases

--| No request leaves the course overfull, whatever the API answers.
theorem neverOverfull ∀ (api: Origin) (request: Request) (course: Course) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: course.Fits):
    Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => respond api request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps Course.Fits course way (Sql.outcomeCalling now answers (() => answer ())))
    (error => before)
    (
      Route.handles (new => bookedKeeps api new course way now answers before),
      Route.handles (id => Sql.keepsWithCalls ((shownReads id).keeps before)),
      ()
    )
-- end every-request
