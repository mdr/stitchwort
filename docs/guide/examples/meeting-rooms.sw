-- Chapter 15: a rule with a clock in it, a rule that old rows are excepted
-- from, the question about pairs of rows that `main` asks, and what a cancel
-- leaves alone. Meeting rooms, booked and cancelled.
import Std (
  Bool,
  Clock,
  Date,
  DecEq,
  Duration,
  Eq,
  Fail,
  Http,
  Iff,
  Instant,
  Json,
  List,
  Nat,
  Result,
  SafeNat,
  Sql,
  Text,
  Throw,
  Void,
  byComputing
)
import Std.Http (ApiError, Hole, Path, Request, Response, Route, Status)
import Std.Http.Method (Delete, Post)
import Std.Sql.Way (Kept)

--| A room is a person's from `starts` until just before `ends`. `cleaned` says
--| that it is left empty for cleaning before and after. The bookings made
--| before there was such a rule have it `False`.
@[sql]
type Booking = {
  id: Nat,
  room: Nat,
  person: Nat,
  starts: Instant,
  ends: Instant,
  cleaned: Bool
}

type Office = { bookings: List Booking }

def Bookings.table: Sql.Table Office Booking := Sql.table .bookings (key := .id) |> .withMade .id

def cleaning: Duration := Duration.ofMinutes 15

--| How long the room stays empty round this booking.
def Booking.gap (booking: Booking): Duration := if booking.cleaned then cleaning else Duration.ofMinutes 0

--| The most bookings a person may have that are still to come.
def most: Nat := 3

--| The bookings of a room that come nearer than `gap` to the time from
--| `starts` to `ends`.
def near (gap: Duration) (room: Nat) (starts ends: Instant): Sql.Query Office Booking :=
  Bookings.table.all
    |> .whereIs .room room
    |> .where .starts (Sql.lessThan (ends.plus gap))
    |> .where .ends (Sql.moreThan (starts.minus gap))

--| How many bookings of this person begin after `now`.
def toCome (person: Nat) (now: Instant): Sql.One Office Nat :=
  Bookings.table.all |> .whereIs .person person |> .where .starts (Sql.moreThan now) |> .total Sql.count

@[json]
type NewBooking = {
  room: SafeNat,
  person: SafeNat,
  starts: Instant,
  ends: Instant
}

def NewBooking.row (new: NewBooking) (id: Nat): Booking :=
  { id, room = new.room.toNat, person = new.person.toNat, starts = new.starts, ends = new.ends, cleaned = True }

def adding (new: NewBooking): Sql.Add Office := Bookings.table.add new.row

def removing (id: Nat): Sql.Write Office := Bookings.table.deleteExisting .id (Sql.is id)

def booked (new: NewBooking): {Clock, Sql Office, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    if (near cleaning new.room.toNat new.starts new.ends).any.fetch then
      Http.refuse Status.conflict "room_taken" "the room is booked then"
    if (toCome new.person.toNat now).fetch ≥ most then
      Http.refuse Status.conflict "too_many" "that person has 3 bookings to come"
    match (adding new).save with
      | Ok id => Http.created [codec := Json.digits] id
      | Err _ => Http.refuse Status.conflict "not_saved" "the booking could not be saved")

def cancelled (id: Nat): {Sql Office, Fail, Throw ApiError} Response := match (removing id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.notFound "no_such_booking" "no booking has that number"

def respond (request: Request): {Clock, Sql Office, Fail, Throw ApiError} Response :=
  Http.Routes.respond
    [
      Route.on Post (Path.from "bookings" |> .body NewBooking) booked,
      Route.on Delete (Path.from "bookings" |> .hole (Hole.nat "booking")) cancelled
    ]
    request

--| Two bookings of a room are apart by the gap of each. Two old ones have
--| none, and may touch.
def Office.Apart (office: Office): Prop :=
  ∀ (one other ∈ office.bookings) => one.room = other.room
    → one.id ≠ other.id
    → other.ends.plus one.gap ≤ one.starts ∨ one.ends.plus one.gap ≤ other.starts

--| 1 for a booking of this person that begins after `time`, and else 0.
def counts (person: Nat) (time: Instant) (booking: Booking): Nat :=
  if booking.person == person && time < booking.starts then 1 else 0

--| At `time` nobody has more bookings to come than they may.
def Office.Limited (office: Office) (time: Instant): Prop :=
  ∀ (person: Nat) => office.bookings.sumBy (counts person time) ≤ most

--| Both rules, at a moment `time`.
type Sound (time: Instant) (office: Office): Prop = {
  apart: office.Apart,
  limited: office.Limited time
}

--| What the database counts is what the rule adds up.
theorem toComeIs ∀ (office: Office) (person: Nat) (now: Instant):
    (toCome person now).value office = office.bookings.sumBy (counts person now) :=
  let counted :=
    (Bookings.table.all |> .whereIs .person person).countWhere
      ((Sql.moreThan now).on .starts)
      (booking => now < booking.starts)
      office
      (booking => rewrite Sql.moreThanHoldsInstant .starts now booking then cases then arithmetic)
  rewrite List.sumByFilter at counted then
    Eq.trans counted (List.sumByCong office.bookings _ (counts person now) (booking => cases))

--| Later, no more is still to come.
theorem fewerLater ∀ (person: Nat) (now time: Instant) (bookings: List Booking)
    (later: now ≤ time):
    bookings.sumBy (counts person time) ≤ bookings.sumBy (counts person now) :=
  List.sumByLe bookings (counts person now) (counts person time) (booking => cases then arithmetic)

--| A booking that isn't near the time from `starts` to `ends` leaves the gap.
theorem clear ∀ (gap: Duration) (starts ends: Instant) (other: Booking)
    (notNear: ((Sql.lessThan (ends.plus gap)).on .starts).holds other = True
      → ((Sql.moreThan (starts.minus gap)).on .ends).holds other = True
      → Void):
    other.ends.plus gap ≤ starts ∨ ends.plus gap ≤ other.starts :=
  match early: other.starts < ends.plus gap, late: other.ends > starts.minus gap with
    | False, _ => Inr arithmetic
    | _, False => Inl arithmetic
    | True, True =>
      Void.impossible
        (notNear
          (rewrite Sql.lessThanHoldsInstant .starts (ends.plus gap) other then arithmetic)
          (rewrite Sql.moreThanHoldsInstant .ends (starts.minus gap) other then arithmetic))

theorem gapLe ∀ (booking: Booking): booking.gap.toMicros ≤ cleaning.toMicros := cases

--| Adding a booking keeps the rules, after what the handler looked at.
theorem addingSound ∀ (time now: Instant) (office after: Office) (new: NewBooking) (id: Nat)
    (before: Sound time office)
    (early: now ≤ time)
    (none: (near cleaning new.room.toNat new.starts new.ends).any.value office = False)
    (few: ((toCome new.person.toNat now).value office ≥ most) = False)
    (done: (adding new).Allows office (Ok (id, after))):
    Sound time after :=
  let free: ∀ (old ∈ office.bookings) => old.room = new.room.toNat
    → old.ends.plus cleaning ≤ new.starts ∨ new.ends.plus cleaning ≤ old.starts :=
    old there same =>
      clear cleaning new.starts new.ends old (first second =>
        (near cleaning new.room.toNat new.starts new.ends).notAny none there (
          Sql.isFinds .room old same,
          first,
          second,
          ()
        ))
  {
    apart = rewrite (adding new).savedIs office id after done then
      (one inOne other inOther sameRoom different =>
        match inOne, inOther with
          | Inl isOne, Inl isOther => Void.impossible (different (rewrite <- isOne, <- isOther))
          | Inl isNew, Inr old =>
            rewrite <- isNew then free other old (rewrite <- isNew at sameRoom then sameRoom.flipped)
          | Inr old, Inl isNew =>
            rewrite <- isNew then
              match free one old (rewrite <- isNew at sameRoom then sameRoom) with
                | Inl earlier => Inr arithmetic [gapLe one]
                | Inr later => Inl arithmetic [gapLe one]
          | Inr old, Inr also => before.apart one old other also sameRoom different),
    limited = person =>
      let added := Bookings.table.addSum (counts person time) done
      let later := fewerLater person now time office.bookings early
      match same: new.person.toNat == person with
        | True => rewrite DecEq.sound same, toComeIs office person now at few then cases then arithmetic
        | False => arithmetic [before.limited person]
  }

--| Taking one away keeps them too.
theorem removingSound ∀ (time: Instant) (office after: Office) (id: Nat)
    (before: Sound time office)
    (done: (removing id).apply office = Ok after):
    Sound time after :=
  {
    apart = rewrite (removing id).savedIs office after done then
      (one inOne other inOther =>
        before.apart one (List.memFilter _ _ inOne).left other (List.memFilter _ _ inOther).left),
    limited = person =>
      rewrite (removing id).savedIs office after done then
        arithmetic [List.sumByFilterLe office.bookings _ (counts person time), before.limited person]
  }

--| Booking keeps the rules at any moment that its own clock isn't past.
theorem bookedKeeps ∀ (time now: Instant) (office: Office) (way: Sql.Way) (new: NewBooking)
    (early: now ≤ time)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcomeAt now (() => booked new)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match none: (near cleaning new.room.toNat new.starts new.ends).any.value office with
      | True => before
      | False =>
        match few: (toCome new.person.toNat now).value office ≥ most with
          | True => before
          | False =>
            match ran: (adding new).onModel way office with
              | Err _ => before
              | Ok (id, after) =>
                addingSound time now office after new id before early none few
                  (Sql.Add.onModelSaved _ way office after id ran)

-- begin cancel
--| A cancel keeps the rules, and leaves every other booking as it was: none
--| is gone, none is changed and none is new.
theorem cancelLeavesTheRest ∀ (time: Instant) (office: Office) (way: Sql.Way) (id: Nat)
    (before: Sound time office):
    Sql.keepsAnswering
      (office => Sound time office)
      (left _ => ∀ (booking: Booking) => booking.id ≠ id → (booking ∈ left.bookings ↔ booking ∈ office.bookings))
      office
      way
      (Sql.outcome (() => cancelled id)) :=
  match saved: (removing id).apply office with
    | Err _ => (before, booking other => Iff.refl _)
    | Ok after => (
      removingSound time office after id before saved,
      rewrite (removing id).savedIs office after saved then
        (booking other =>
          {
            forward = there => (List.memFilter _ _ there).left,
            backward = there =>
              List.memFilterIntro _ _ there (rewrite Sql.isHoldsNat .id id booking then DecEq.trueOfNe other)
          })
    )
-- end cancel

--| A request that came, by the clock of the copy that took it, no later than
--| `time`.
type Timely (time: Instant) = {
  now: Instant,
  request: Request,
  early: now ≤ time
}

theorem everyRequestKeeps ∀ (time: Instant)
    (asked: Timely time)
    (office: Office) (way: Sql.Way)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcomeAt asked.now (() => respond asked.request)) :=
  Http.Routes.everyHandler _ asked.request
    (answer => Sql.keeps (office => Sound time office) office way (Sql.outcomeAt asked.now (() => answer ())))
    (error => before)
    (
      Route.handles (new => bookedKeeps time asked.now office way new asked.early before),
      Route.handles (id => Sql.keepsWithClock (cancelLeavesTheRest time office way id before).keeps),
      ()
    )

--| After any requests, mixed in any way, all of which came by `time`, both
--| rules hold at `time`.
theorem everyMixtureKeeps ∀ (time: Instant) (office: Office)
    (turns: List (Sql.Turn (Timely time)))
    (before: Sound time office):
    Sound time (Sql.mixed (asked => Sql.outcomeAt asked.now (() => respond asked.request)) office turns).now :=
  Sql.everyMixtureKeeps
    (office => Sound time office) _
    office
    turns
    (asked way now before => everyRequestKeeps time asked now way before)
    before

theorem emptySound ∀ (time: Instant): Sound time { bookings = [] } :=
  { apart = one none => Void.impossible none, limited = person => byComputing }

-- begin question
--| The bookings that this one's gap doesn't leave room for.
def tooNear (booking: Booking): Sql.Query Office Booking :=
  (near booking.gap booking.room booking.starts booking.ends).whereThat ((Sql.is booking.id).on .id).not

--| What breaks a rule, in words: each booking and each person at most once.
def broken (): {Clock, Sql Office, Fail} List Text :=
  let now := Clock.now ()
  let bookings := Bookings.table.all.fetch
  let crowded := bookings.flatMap (booking =>
    if (tooNear booking).any.fetch then ["booking ${booking.id} is too near another"] else [])
  let busy := (bookings.map .person).unique.flatMap (person =>
    if (toCome person now).fetch > most then ["person ${person} has more than 3 to come"] else [])
  [..crowded, ..busy]
-- end question

-- begin apart-at-start
--| If no booking has another too near, the rooms' rule holds.
theorem apartAtStart ∀ (office: Office)
    (answers: ∀ (booking ∈ office.bookings) => (tooNear booking).any.value office = False):
    office.Apart :=
  one inOne other inOther sameRoom different =>
    clear one.gap one.starts one.ends other (first second =>
      (tooNear one).notAny (answers one inOne) inOther (
        Sql.isFinds .room other sameRoom.flipped,
        first,
        second,
        rewrite Sql.notIsHoldsNat .id one.id other then DecEq.trueOfNe (same => different same.flipped),
        ()
      ))
-- end apart-at-start

--| If nobody who has a booking has too many to come, the persons' rule holds,
--| now and at any later moment.
theorem limitedAtStart ∀ (office: Office) (now time: Instant)
    (later: now ≤ time)
    (answers: ∀ (booking ∈ office.bookings) => ((toCome booking.person now).value office > most) = False):
    office.Limited time :=
  person =>
    let fewer := fewerLater person now time office.bookings later
    match some: 0 < office.bookings.sumBy (counts person now) with
      | False => arithmetic
      | True =>
        let (booking, there, counted) := List.sumByPositive office.bookings (counts person now) some
        let its: booking.person = person := match same: booking.person == person with
          | True => DecEq.sound same
        let theirs := answers booking there
        rewrite its, toComeIs office person now at theirs then arithmetic

def at (hour minute: Nat): Instant :=
  (Instant.at (Date.of 2026 12 28) 0 0 0).plus (Duration.ofMinutes (hour * 60 + minute))

--| Booked before there was a gap for cleaning: person 7 has room 1 from ten
--| to eleven, and person 8 has it straight after.
def office: Office := {
  bookings = [
    { id = 1, room = 1, person = 7, starts = at 10 0, ends = at 11 0, cleaned = False },
    { id = 2, room = 1, person = 8, starts = at 11 0, ends = at 12 0, cleaned = False }
  ]
}

--| The answers, all asked at eight o'clock, and the office afterwards.
def served (requests: List Request): (Office, List Nat) := Sql.onModel office Kept (() =>
  Clock.fixed (at 8 0) (() => requests.map (request => (Http.answer respond request).status.code)))

def book (person: SafeNat) (starts ends: Instant): Request :=
  Http.Test.post "/bookings" ({ room = 1, person, starts, ends }: NewBooking)

test "a quarter of an hour stays free round a new booking" :=
  (served [book 9 (at 12 14) (at 13 0), book 9 (at 12 15) (at 13 0), book 9 (at 9 0) (at 9 46)]).snd == [409, 201, 409]

test "a fourth booking to come is refused" :=
  (served ([15, 16, 17, 18].map (hour => book 9 (at hour 0) (at hour 30)))).snd == [201, 201, 201, 409]

test "a cancel takes that booking away and no other" :=
  let (after, answers) := served [Http.Test.delete "/bookings/1", Http.Test.delete "/bookings/1"]
  after.bookings.map .id == [2] ∧ answers == [204, 404]

-- begin question-tests
--| What `main` finds wrong, asked at eight o'clock.
def found (bookings: List Booking): {Fail} List Text :=
  (Sql.onModel { bookings } Kept (() => Clock.fixed (at 8 0) broken)).snd

test "two old bookings may touch, and an old and a new one may not" :=
  found office.bookings == []
    ∧ found (office.bookings.map (booking => { booking | cleaned = booking.id == 2 }))
      == ["booking 2 is too near another"]

test "a person with four bookings to come is named once" :=
  let rooms := [1, 2, 3, 4]
  found (rooms.map (room => { id = room, room, person = 7, starts = at 10 0, ends = at 11 0, cleaned = True }))
    == ["person 7 has more than 3 to come"]
-- end question-tests
