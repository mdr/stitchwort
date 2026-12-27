-- Handlers that decide in a transaction and go on after it, each proved in two
-- parts: `Sql.keepsGiving` of the transaction, from the state it counted, and the
-- steps of the rest, which may lean on what the transaction gave. One calls
-- another service in between, one asks the time first, one calls nobody, and one
-- is a worker. The rule holds only where the count was made, so no proof step by
-- step reaches it. (docs/guide, chapter 16; SW-8769)
import Std (Bool, Clock, Empty, Eq, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Http (Client, Hole, Origin, Path, Problem)
import Std.Http.Method (Get)

--| `guest` is the number of whoever has it, and `pay` where they pay.
@[sql]
type Place = { id: Nat, guest: Nat, since: Instant, pay: Option Text }

type Course = { places: List Place }

def Places.table: Sql.Table Course Place := Sql.table .places (key := .id) |> .withMade .id

def wheels: Nat := 8

def taken: Sql.One Course Nat := Places.table.all.total Sql.count

def holding (guest: Nat) (since: Instant): Sql.Add Course := Places.table.add (id => { id, guest, since, pay = None })

--| Writes down where a guest pays, for a place of theirs.
def paidAt (guest id: Nat) (pay: Text): Sql.Write Course :=
  Places.table.setThat [Sql.to .pay (Some pay)] (((Sql.is id).on .id).and ((Sql.is guest).on .guest))

--| Holds a place, if there is one, and gives its number and whose it is.
def held (guest: Nat) (now: Instant): {Sql Course, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  if taken.fetch ≥ wheels then Throw.throw "full"
  match (holding guest now).save with
    | Ok id => (id, guest)
    | Err _ => Throw.throw "not held")

def addressOf (api: Origin) (id: Nat): {Client} Result Text Problem :=
  Client.call Get api (Path.from "pay" |> .hole (Hole.nat "place")) id Text

--| Saves the address. It calls nobody, and its type says so.
def linked (place: (Nat, Nat)) (pay: Text): {Sql Course, Fail, Throw Text} Text :=
  let (id, guest) := place
  match (paidAt guest id pay).save with
    | Ok _ => pay
    | Err _ => Throw.throw "not saved"

def answered (place: (Nat, Nat)) (answer: Result Text Problem): {Sql Course, Fail, Throw Text} Text := match answer with
  | Err problem => Throw.throw problem.describe
  | Ok pay => linked place pay

def asked (api: Origin) (place: (Nat, Nat)): {Client, Sql Course, Fail, Throw Text} Text :=
  answered place (addressOf api place.fst)

--| No more places are held than there are, and none of guest `other`'s has an address.
type Kept (other: Nat) (course: Course): Prop = {
  fits: course.places.length ≤ wheels,
  apart: ∀ (place ∈ course.places) => place.guest = other → place.pay = None
}

theorem holdingKeeps ∀ (other: Nat) (course after: Course) (guest: Nat) (now: Instant) (id: Nat)
    (before: Kept other course)
    (free: (taken.value course ≥ wheels) = False) (done: (holding guest now).Allows course (Ok (id, after))):
    Kept other after :=
  rewrite (holding guest now).savedIs course id after done then
    {
      fits = arithmetic,
      apart = place there theirs =>
        match there with
          | Inl new => rewrite <- new
          | Inr old => before.apart place old theirs
    }

--| An address for somebody else's place keeps the rule: it needs to know whose the place is.
theorem paidAtKeeps ∀ (other guest id: Nat) (pay: Text)
    (not: guest ≠ other):
    (paidAt guest id pay).Keeps (course => Kept other course) :=
  course after before done =>
    rewrite (paidAt guest id pay).savedIs course after done then
      {
        fits = arithmetic [before.fits, List.lengthMap course.places _],
        apart = place there theirs =>
          match List.memMapIf _ _ _ place there with
            | (old, _, Inl (picked, same)) =>
              Void.impossible
                (match byId: old.id == id, byGuest: old.guest == guest with
                  | _, True => not (Eq.trans byGuest.read.flipped (rewrite same at theirs then theirs))
                  | True, False => Bool.falseNotTrue picked)
            | (old, wasThere, Inr (_, same)) =>
              rewrite same then before.apart old wasThere (rewrite same at theirs then theirs)
      }

--| Holding a place keeps the rule, from the course that was counted, and gives one of the guest's own.
theorem heldGives ∀ (other: Nat) (course: Course) (way: Sql.Way) (guest: Nat) (now: Instant)
    (before: Kept other course):
    Sql.keepsGiving
      (course => Kept other course)
      (place => place.snd = guest)
      course
      way
      (Sql.outcome (() => held guest now)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match free: taken.value course ≥ wheels with
      | True => before
      | False =>
        match ran: (holding guest now).onModel way.asked course with
          | Err _ => before
          | Ok (id, after) => (
            holdingKeeps other course after guest now id before free (Sql.Add.onModelSaved _ _ course after id ran),
            byComputing
          )

theorem linkedSteps ∀ (other: Nat) (place: (Nat, Nat)) (pay: Text)
    (not: place.snd ≠ other):
    Sql.Steps (course => Kept other course) (() => linked place pay) :=
  let (id, guest) := place
  now kept => (paidAtKeeps other guest id pay not).step kept (saved := byComputing) (refused := _ => .impossible)

theorem askedSteps ∀ (other: Nat) (api: Origin) (place: (Nat, Nat))
    (not: place.snd ≠ other):
    Sql.StepsCalling (course => Kept other course) (() => asked api place) :=
  Sql.StepsCalling.callThenSql [call := () => addressOf api place.fst] [next := answered place] (match
    | Err _ => .impossible
    | Ok pay => linkedSteps other place pay not)

--| Given the time.
@[allow "split-transaction"] -- the second write takes no place
def booked (api: Origin) (guest: Nat) (now: Instant): {Client, Sql Course, Fail, Throw Text} Text :=
  asked api (held guest now)

theorem bookedKeeps ∀ (other: Nat) (api: Origin) (guest: Nat) (time: Instant) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.outcomeCalling now answers (() => booked api guest time)) :=
  Sql.keepsThenCallingNoClock [next := asked api] (heldGives other course way guest time before) (place theirs =>
    askedSteps other api place (rewrite theirs then not))

--| Asks the time itself.
@[allow "split-transaction"] -- the second write takes no place
def bookedNow (api: Origin) (guest: Nat): {Client, Clock, Sql Course, Fail, Throw Text} Text :=
  let now := Clock.now ()
  asked api (held guest now)

theorem bookedNowKeeps ∀ (other: Nat) (api: Origin) (guest: Nat) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.outcomeCalling now answers (() => bookedNow api guest)) :=
  Sql.keepsThenCallingAt
    [first := held guest]
    [next := _ => asked api]
    (heldGives other course way guest now before)
    (place theirs => askedSteps other api place (rewrite theirs then not))

--| What a route makes of the answer changes nothing.
theorem writtenKeeps ∀ (other: Nat) (api: Origin) (guest: Nat) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps
      (course => Kept other course)
      course
      way
      (Sql.outcomeCalling now answers (() => Http.okText "text/plain" (bookedNow api guest))) :=
  Sql.keepsMapAnswerCalling (bookedNowKeeps other api guest course way now answers not before)

--| Calls nobody: the address is known.
@[allow "split-transaction"] -- the second write takes no place
def bookedHere (guest: Nat) (now: Instant): {Sql Course, Fail, Throw Text} Text := linked (held guest now) "at the desk"

theorem bookedHereKeeps ∀ (other guest: Nat) (now: Instant) (course: Course) (way: Sql.Way)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.outcome (() => bookedHere guest now)) :=
  Sql.keepsThenSteps
    [next := place => linked place "at the desk"]
    (heldGives other course way guest now before)
    (place theirs => linkedSteps other place "at the desk" (rewrite theirs then not))

--| The same, in a service where another handler calls.
theorem bookedHereServed ∀ (other guest: Nat) (time: Instant) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.outcomeCalling now answers (() => bookedHere guest time)) :=
  Sql.keepsWithCalls (bookedHereKeeps other guest time course way not before)

--| A worker's: holds a place for a guest on the waiting list, if there is one.
def claimed (guest: Nat) (now: Instant): {Sql Course, Fail} Option Nat := Throw.never (() =>
  Sql.transaction (() => if taken.fetch ≥ wheels then None else (holding guest now).save |> match some | Ok id => id))

def told (guest id: Nat) (answer: Result Text Problem): {Sql Course, Fail} () := match answer with
  | Err _ => ()
  | Ok pay =>
    match (paidAt guest id pay).save with
      | Ok _ => ()
      | Err _ => Fail.fail "not saved"

def tell (api: Origin) (guest: Nat): (place: Option Nat) → {Client, Sql Course, Fail} ()
  | None => ()
  | Some id => told guest id (addressOf api id)

@[allow "split-transaction"] -- the second write takes no place
def offered (api: Origin) (guest: Nat) (now: Instant): {Client, Sql Course, Fail} () :=
  tell api guest (claimed guest now)

theorem claimedGives ∀ (other: Nat) (course: Course) (way: Sql.Way) (guest: Nat) (now: Instant)
    (before: Kept other course):
    Sql.keepsGiving
      (course => Kept other course)
      (_ => Unit)
      course
      way
      (Sql.outcome [r := Empty] (() => claimed guest now)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match free: taken.value course ≥ wheels with
      | True => (before, ())
      | False =>
        match ran: (holding guest now).onModel way.asked course with
          | Err _ => (before, ())
          | Ok (id, after) => (
            holdingKeeps other course after guest now id before free (Sql.Add.onModelSaved _ _ course after id ran),
            ()
          )

theorem tellSteps ∀ (other: Nat) (api: Origin) (guest: Nat) (place: Option Nat)
    (not: guest ≠ other):
    Sql.WorkerSteps (course => Kept other course) (() => tell api guest place) :=
  match place with
    | None => _ _ => byComputing
    | Some id => Sql.WorkerSteps.callThenSql [call := () => addressOf api id] [next := told guest id] (match
      | Err _ => byComputing
      | Ok pay => now kept =>
        (paidAtKeeps other guest id pay not).step kept (saved := byComputing) (refused := _ => .impossible))

theorem offeredKeeps ∀ (other: Nat) (api: Origin) (guest: Nat) (time: Instant) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.workerOutcome now answers (() => offered api guest time)) :=
  Sql.keepsThenWorkingNoClock [next := tell api guest] (claimedGives other course way guest time before) (place _ =>
    tellSteps other api guest place not)

--| Calls nobody, and asks the time itself.
@[allow "split-transaction"] -- the second write takes no place
def bookedHereNow (guest: Nat): {Clock, Sql Course, Fail, Throw Text} Text :=
  let now := Clock.now ()
  linked (held guest now) "at the desk"

theorem bookedHereNowKeeps ∀ (other guest: Nat) (now: Instant) (course: Course) (way: Sql.Way)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.outcomeAt now (() => bookedHereNow guest)) :=
  Sql.keepsThenStepsAt
    [first := held guest]
    [next := _ place => linked place "at the desk"]
    (heldGives other course way guest now before)
    (place theirs => Sql.Steps.withClock (linkedSteps other place "at the desk" (rewrite theirs then not)))

--| A worker that asks the time itself.
@[allow "split-transaction"] -- the second write takes no place
def offeredNow (api: Origin) (guest: Nat): {Client, Clock, Sql Course, Fail} () :=
  let now := Clock.now ()
  tell api guest (claimed guest now)

theorem offeredNowKeeps ∀ (other: Nat) (api: Origin) (guest: Nat) (course: Course) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (not: guest ≠ other)
    (before: Kept other course):
    Sql.keeps (course => Kept other course) course way (Sql.workerOutcome now answers (() => offeredNow api guest)) :=
  Sql.keepsThenWorkingAt
    [first := claimed guest]
    [next := _ => tell api guest]
    (claimedGives other course way guest now before)
    (place _ => tellSteps other api guest place not)
