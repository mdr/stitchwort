--| The rules of the bookings, proved for every request and any mixture of them.
namespace Meeting.Proofs

import Meeting.Service (
  Asked,
  Booking,
  BookingId,
  Bookings,
  Moving,
  Office,
  PersonId,
  Room,
  RoomId,
  Rooms,
  adding,
  bookingById,
  booked,
  Wanted,
  cancelled,
  free,
  inTheWay,
  listed,
  mostToCome,
  othersInTheWay,
  othersInRoom,
  inRoom,
  cleaning,
  othersToCome,
  moved,
  moving,
  refused,
  removing,
  respond,
  roomById,
  roomFor,
  sensible,
  toCome
)
import Std (
  Bool,
  Date,
  DecEq,
  Duration,
  Eq,
  Fail,
  Http,
  Instant,
  List,
  Nat,
  Option,
  Ord,
  Result,
  Sql,
  Void,
  auto,
  byComputing
)
import Std.Http (ApiError, Request, Response, Route)
import Std.Sql.Clash (CheckFails, NoSuchRow)

--| One ends before, or just when, the other begins.
def Booking.Apart (a b: Booking): Prop := a.ends ≤ b.starts ∨ b.ends ≤ a.starts

--| No two bookings of a room share a moment.
def Office.NoOverlap (office: Office): Prop :=
  ∀ (a b ∈ office.bookings) => a.room = b.room → a.id ≠ b.id → Booking.Apart a b

--| There is time for cleaning between the two.
def Booking.ApartBy (a b: Booking) (length: Duration): Prop :=
  a.ends.plus length ≤ b.starts ∨ b.ends.plus length ≤ a.starts

--| Between two bookings of a room there is time for cleaning, unless both were
--| made before there was such a rule.
def Office.Clean (office: Office): Prop :=
  ∀ (a b ∈ office.bookings) => a.room = b.room
    → a.id ≠ b.id
    → a.cleaned = True ∨ b.cleaned = True
    → Booking.ApartBy a b cleaning

--| Each booking's room is there, and has a seat for everyone.
def Office.Seated (office: Office): Prop :=
  ∀ (booking ∈ office.bookings) => ∃ (room ∈ office.rooms) => room.id = booking.room.value ∧ booking.people ≤ room.seats

--| 1 for a booking of this person that begins after `time`, and else 0.
def counts (person: PersonId) (time: Instant) (booking: Booking): Nat :=
  if booking.person == person && time < booking.starts then 1 else 0

--| At `time` nobody has more bookings to come than they may.
def Office.Limited (office: Office) (time: Instant): Prop :=
  ∀ (person: PersonId) => office.bookings.sumBy (counts person time) ≤ mostToCome

--| All the rules, at a moment `time`. `tables` is what the tables declare:
--| numbers that differ, and lengths that are sensible.
type Sound (time: Instant) (office: Office): Prop = {
  tables: Bookings.table.Enforced office,
  apart: office.NoOverlap,
  clean: office.Clean,
  seated: office.Seated,
  limited: office.Limited time
}

--| A booking the query for a move didn't find is apart from the time asked for.
theorem clearOfOthers ∀ (office: Office) (id: BookingId) (room: RoomId) (starts ends: Instant) (booking: Booking)
    (none: (othersInRoom id room starts ends).any.value office = False)
    (there: booking ∈ office.bookings)
    (same: booking.room = room)
    (other: booking.id ≠ id.value):
    booking.ends ≤ starts ∨ ends ≤ booking.starts :=
  match Ord.lessOrLe starts booking.ends, Ord.lessOrLe booking.starts ends with
    | Inr before, _ => Inl before
    | _, Inr after => Inr after
    | Inl second, Inl first =>
      Void.impossible
        ((othersInRoom id room starts ends).notAny none there (
          rewrite Sql.lessThanHoldsInstant .starts ends booking then arithmetic,
          rewrite Sql.moreThanHoldsInstant .ends starts booking then arithmetic,
          Sql.isFinds .room booking same,
          rewrite Sql.notIsHoldsNat .id id.value booking then DecEq.trueOfNe other,
          ()
        ))

--| A booking the query didn't find is apart from the time asked for.
theorem clear ∀ (office: Office) (room: RoomId) (starts ends: Instant) (booking: Booking)
    (none: (inRoom room starts ends).any.value office = False)
    (there: booking ∈ office.bookings)
    (same: booking.room = room):
    booking.ends ≤ starts ∨ ends ≤ booking.starts :=
  match Ord.lessOrLe starts booking.ends, Ord.lessOrLe booking.starts ends with
    | Inr before, _ => Inl before
    | _, Inr after => Inr after
    | Inl second, Inl first =>
      Void.impossible
        ((inRoom room starts ends).notAny none there (
          rewrite Sql.lessThanHoldsInstant .starts ends booking then arithmetic,
          rewrite Sql.moreThanHoldsInstant .ends starts booking then arithmetic,
          Sql.isFinds .room booking same,
          ()
        ))

--| With the time for cleaning on both sides, there is that much between.
theorem cleanOf ∀ (a: Booking) (starts ends: Instant)
    (free: a.ends ≤ starts.minus cleaning ∨ ends.plus cleaning ≤ a.starts):
    a.ends.plus cleaning ≤ starts ∨ ends.plus cleaning ≤ a.starts :=
  match free with
    | Inl before => Inl arithmetic
    | Inr after => Inr after

theorem apartIfClean ∀ (a b: Booking) (clean: Booking.ApartBy a b cleaning): Booking.Apart a b := match clean with
  | Inl before => Inl arithmetic
  | Inr after => Inr arithmetic

theorem apartEitherWay ∀ (a b: Booking) (clean: Booking.ApartBy a b cleaning): Booking.ApartBy b a cleaning :=
  match clean with
    | Inl before => Inr before
    | Inr after => Inl after

--| If any two bookings of a room were both there before, or have time for
--| cleaning between them, both rules about times are kept.
theorem timesKept ∀ (office after: Office) (apart: office.NoOverlap) (clean: office.Clean)
    (pairs: ∀ (a b ∈ after.bookings) => a.room = b.room
      → a.id ≠ b.id
      → (a ∈ office.bookings ∧ b ∈ office.bookings) ∨ Booking.ApartBy a b cleaning):
    after.NoOverlap ∧ after.Clean :=
  (
    (a inA b inB sameRoom different =>
      match pairs a inA b inB sameRoom different with
        | Inl (wasA, wasB) => apart a wasA b wasB sameRoom different
        | Inr between => apartIfClean a b between),
    (a inA b inB sameRoom different either =>
      match pairs a inA b inB sameRoom different with
        | Inl (wasA, wasB) => clean a wasA b wasB sameRoom different either
        | Inr between => between)
  )

--| What the database counts is what the rule adds up.
theorem toComeIs ∀ (office: Office) (person: PersonId) (now: Instant):
    ((toCome person now).total Sql.count).value office = office.bookings.sumBy (counts person now) :=
  let counted :=
    (Bookings.table.all |> .whereIs .person person).countWhere
      ((Sql.moreThan now).on .starts)
      (booking => now < booking.starts)
      office
      (booking => rewrite Sql.moreThanHoldsInstant .starts now booking then cases then arithmetic)
  rewrite List.sumByFilter at counted then
    Eq.trans counted (List.sumByCong office.bookings _ (counts person now) (booking => cases))

theorem countsLe ∀ (person: PersonId) (time: Instant) (booking: Booking): counts person time booking ≤ 1 := cases

theorem countsNone ∀ (person: PersonId) (time: Instant) (booking: Booking)
    (other: (booking.person == person) = False):
    counts person time booking = 0 :=
  rewrite other

--| Later, no more is still to come.
theorem fewerLater ∀ (person: PersonId) (now time: Instant) (bookings: List Booking)
    (later: now ≤ time):
    bookings.sumBy (counts person time) ≤ bookings.sumBy (counts person now) :=
  List.sumByLe bookings (counts person now) (counts person time) (booking => cases then arithmetic)

--| Every saved write of the bookings keeps what their table declares.
theorem bookingsKeep: Bookings.table.Keeps Bookings.table.Enforced := _ _ _ _ => auto

--| Adding a booking keeps the rules, after what the handler looked at.
theorem addingSound ∀ (time now: Instant) (office after: Office) (asked: Asked) (id: Nat) (room: Room)
    (before: Sound time office)
    (early: now ≤ time)
    (there: room ∈ office.rooms)
    (its: room.id = asked.room.value)
    (fits: (room.seats < asked.people.toNat) = False)
    (none: (inTheWay asked.room asked.starts asked.ends).any.value office = False)
    (few: (((toCome asked.person now).total Sql.count).value office ≥ mostToCome) = False)
    (done: (adding asked).Allows office (Ok (id, after))):
    Sound time after :=
  let times :=
    timesKept office after before.apart before.clean
      (rewrite (adding asked).savedIs office id after done then
        (a inA b inB sameRoom different =>
          match inA, inB with
            | Inl isA, Inl isB => Void.impossible (different (rewrite <- isA, <- isB))
            | Inl isNew, Inr old =>
              let free :=
                cleanOf b asked.starts asked.ends
                  (clear office asked.room
                    (asked.starts.minus cleaning)
                    (asked.ends.plus cleaning)
                    b
                    none
                    old
                    (rewrite <- isNew at sameRoom then sameRoom.flipped))
              Inr (rewrite <- isNew then apartEitherWay b (asked.row id) free)
            | Inr old, Inl isNew =>
              Inr
                (rewrite <- isNew then
                  cleanOf a asked.starts asked.ends
                    (clear office asked.room
                      (asked.starts.minus cleaning)
                      (asked.ends.plus cleaning)
                      a
                      none
                      old
                      (rewrite <- isNew at sameRoom then sameRoom)))
            | Inr oldA, Inr oldB => Inl (oldA, oldB)))
  {
    tables = bookingsKeep.add before.tables done,
    apart = times.left,
    clean = times.right,
    seated = rewrite (adding asked).savedIs office id after done then
      (booking member =>
        match member with
          | Inl isNew => rewrite <- isNew then (room, there, its, arithmetic)
          | Inr old => before.seated booking old),
    limited = person =>
      let added := Bookings.table.addSum (counts person time) done
      let later := fewerLater person now time office.bookings early
      match same: asked.person == person with
        | True => rewrite DecEq.sound same at few then arithmetic [toComeIs office person now, countsLe person time _]
        | False => arithmetic [before.limited person, countsNone person time (asked.row id) same]
  }

--| 1 for a booking to come of this person's that isn't the one numbered `id`.
def countsOther (id: Nat) (person: PersonId) (time: Instant) (booking: Booking): Nat :=
  if booking.id == id then 0 else counts person time booking

--| All the bookings to come are the others and the one.
theorem othersAndOne ∀ (office: Office) (one: Booking) (person: PersonId)
    (time: Instant) (keyed: Bookings.table.Keyed office)
    (there: one ∈ office.bookings):
    office.bookings.sumBy (counts person time)
      = office.bookings.sumBy (countsOther one.id person time) + counts person time one :=
  let parts := List.sumBySplit office.bookings (counts person time) (countsOther one.id person time) (booking =>
    cases then arithmetic)
  let only := List.sumByFilter office.bookings (counts person time) (Sql.Condition.holds ((Sql.is one.id).on .id))
  rewrite Bookings.table.onlyRow .id keyed there byComputing byComputing at only then
    let same :=
      List.sumByCong office.bookings
        (booking => counts person time booking - countsOther one.id person time booking)
        (booking => if ((Sql.is one.id).on .id).holds booking then counts person time booking else 0)
        (booking => rewrite Sql.isHoldsNat .id one.id booking then cases)
    arithmetic

theorem othersToComeIs ∀ (office: Office) (id: BookingId) (person: PersonId) (now: Instant):
    ((othersToCome id person now).total Sql.count).value office
      = office.bookings.sumBy (countsOther id.value person now) :=
  let counted :=
    (toCome person now).countWhere
      ((Sql.is id.value).on .id).not
      (booking => !(booking.id == id.value))
      office
      (booking => Sql.notIsHoldsNat .id id.value booking)
  rewrite List.sumByFilter, List.sumByFilter at counted then
    Eq.trans counted (List.sumByCong office.bookings _ (countsOther id.value person now) (booking => cases))

theorem fewerOthersLater ∀ (id: Nat) (person: PersonId) (now time: Instant) (bookings: List Booking)
    (later: now ≤ time):
    bookings.sumBy (countsOther id person time) ≤ bookings.sumBy (countsOther id person now) :=
  List.sumByLe bookings (countsOther id person now) (countsOther id person time) (booking => cases then arithmetic)

--| What a booking is once it has moved.
def Booking.movedTo (booking: Booking) (to: Moving): Booking :=
  { booking | room = to.room, starts = to.starts, ends = to.ends, cleaned = True }

--| After a move, a booking is the one that moved or another, which stayed.
theorem afterMove ∀ (office after: Office) (id: BookingId) (to: Moving)
    (one booking: Booking) (keyed: Bookings.table.Keyed office)
    (its: one ∈ office.bookings ∧ one.id = id.value)
    (done: (moving id to).apply office = Ok after)
    (there: booking ∈ after.bookings):
    booking = one.movedTo to ∨ booking ∈ office.bookings ∧ booking.id ≠ id.value :=
  rewrite (moving id to).savedIs office after done at there then
    match List.memMapIf _ _ _ booking there with
      | (old, was, Inl (isIt, changed)) =>
        let isOne: old = one :=
          Bookings.table.sameRow .id keyed was its.left
            (rewrite its.right then Sql.isSound .id id.value old isIt)
            byComputing
            byComputing
        Inl (rewrite changed, isOne)
      | (old, was, Inr (notIt, same)) =>
        Inr
          (rewrite same then
            (was, isIt => Void.impossible (Bool.falseNotTrue (rewrite <- notIt then Sql.isFinds .id old isIt))))

--| Moving a booking keeps the rules, after what the handler looked at.
theorem movingSound ∀ (time now: Instant) (office after: Office) (id: BookingId) (to: Moving)
    (one: Booking) (room: Room)
    (before: Sound time office)
    (early: now ≤ time)
    (its: one ∈ office.bookings ∧ one.id = id.value)
    (there: room ∈ office.rooms ∧ room.id = to.room.value)
    (fits: (room.seats < one.people) = False)
    (none: (othersInTheWay id to.room to.starts to.ends).any.value office = False)
    (few: (((othersToCome id one.person now).total Sql.count).value office ≥ mostToCome) = False)
    (done: (moving id to).apply office = Ok after):
    Sound time after :=
  let keyed := before.tables.keyed
  let what := (booking member => afterMove office after id to one booking keyed its done member)
  let rooms: after.rooms = office.rooms := rewrite (moving id to).savedIs office after done
  let free :=
    (b was other sameRoom =>
      cleanOf b to.starts to.ends
        (clearOfOthers office id to.room
          (to.starts.minus cleaning)
          (to.ends.plus cleaning)
          b
          none
          was
          sameRoom
          other): ∀ (b ∈ office.bookings) => b.id ≠ id.value
      → b.room = to.room
      → b.ends.plus cleaning ≤ to.starts ∨ to.ends.plus cleaning ≤ b.starts)
  let times := timesKept office after before.apart before.clean (a inA b inB sameRoom different =>
    match what a inA, what b inB with
      | Inl isA, Inl isB => Void.impossible (different (rewrite isA, isB))
      | Inl isA, Inr (wasB, otherB) =>
        Inr
          (rewrite isA then
            apartEitherWay b (one.movedTo to) (free b wasB otherB (rewrite isA at sameRoom then sameRoom.flipped)))
      | Inr (wasA, otherA), Inl isB => Inr (rewrite isB then free a wasA otherA (rewrite isB at sameRoom then sameRoom))
      | Inr (wasA, _), Inr (wasB, _) => Inl (wasA, wasB))
  {
    tables = bookingsKeep.setExisting before.tables done,
    apart = times.left,
    clean = times.right,
    seated = booking member =>
      match what booking member with
        | Inl isIt => rewrite isIt, rooms then (room, there.left, there.right, arithmetic)
        | Inr (was, _) => rewrite rooms then before.seated booking was,
    limited = person =>
      let saved := (Bookings.table.setExistingSaved office after _ _ done).left
      let changed: after.bookings.sumBy (counts person time) + counts person time one
        = office.bookings.sumBy (counts person time) + counts person time (one.movedTo to) :=
        Bookings.table.setSum .id (counts person time) keyed its.left its.right byComputing saved
      match same: one.person == person with
        | True =>
          let all := othersAndOne office one person time keyed its.left
          let later := fewerOthersLater one.id person now time office.bookings early
          let few: (office.bookings.sumBy (countsOther one.id person now) ≥ mostToCome) = False :=
            rewrite its.right, <- othersToComeIs office id person now, <- DecEq.sound same then few
          arithmetic [countsLe person time (one.movedTo to)]
        | False => arithmetic [before.limited person, countsNone person time (one.movedTo to) same]
  }

theorem removingSound ∀ (time: Instant) (office after: Office) (id: BookingId)
    (before: Sound time office)
    (done: (removing id).apply office = Ok after):
    Sound time after :=
  {
    tables = bookingsKeep.deleteExisting before.tables done,
    apart = rewrite (removing id).savedIs office after done then
      (a inA b inB => before.apart a (List.memFilter _ _ inA).left b (List.memFilter _ _ inB).left),
    clean = rewrite (removing id).savedIs office after done then
      (a inA b inB => before.clean a (List.memFilter _ _ inA).left b (List.memFilter _ _ inB).left),
    seated = rewrite (removing id).savedIs office after done then
      (booking member => before.seated booking (List.memFilter _ _ member).left),
    limited = person =>
      rewrite (removing id).savedIs office after done then
        arithmetic [List.sumByFilterLe office.bookings _ (counts person time), before.limited person]
  }

--| Making the answer reads nothing and writes nothing.
theorem bookingsShown ∀ (rows: List Booking):
    Sql.OnlyReads [db := Office] [r := ApiError] (() => Http.ok (rows.map (booking => booking.view))) :=
  rule => Sql.Steps.mapThen (booking => cases) (views => cases)

theorem roomsShown ∀ (rows: List Room):
    Sql.OnlyReads [db := Office] [r := ApiError] (() => Http.ok (rows.map (room => room.view))) :=
  rule => Sql.Steps.mapThen (room => cases) (views => cases)

theorem listedReads ∀ (room: RoomId) (day: Option Date): Sql.OnlyReads (() => listed room day) := rule =>
  match day with
    | None => cases
    | Some day =>
      (now way kept =>
        match (roomById room).any.value now with
          | False => cases
          | True => (now way kept => bookingsShown _ rule))

theorem freeReads ∀ (wanted: Wanted): Sql.OnlyReads (() => free wanted) := rule =>
  match wanted.starts, wanted.ends with
    | None, _ => cases
    | Some _, None => cases
    | Some starts, Some ends =>
      match sensible starts ends, wanted.people with
        | False, _ => cases
        | True, None => cases
        | True, Some people => (now way kept => roomsShown _ rule)

theorem roomFound ∀ (office: Office) (way: Sql.Way) (id: RoomId) (room: Room)
    (found: (roomById id).first.means way office = Some room):
    room ∈ office.rooms ∧ room.id = id.value :=
  Rooms.table.all.firstWhereIs .id id.value way office room found

theorem bookingFound ∀ (office: Office) (way: Sql.Way) (id: BookingId) (booking: Booking)
    (found: (bookingById id).first.means way office = Some booking):
    booking ∈ office.bookings ∧ booking.id = id.value :=
  Bookings.table.all.firstWhereIs .id id.value way office booking found

theorem bookedKeeps ∀ (time now: Instant) (office: Office) (way: Sql.Way) (asked: Asked)
    (early: now ≤ time)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcomeAt now (() => booked asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match found: (roomById asked.room).first.means way office with
      | None => before
      | Some room =>
        match fits: room.seats < asked.people.toNat with
          | True => before
          | False =>
            match none: (inTheWay asked.room asked.starts asked.ends).any.value office with
              | True => before
              | False =>
                match few: ((toCome asked.person now).total Sql.count).value office ≥ mostToCome with
                  | True => before
                  | False =>
                    match ran: (adding asked).onModel way office with
                      | Err (CheckFails _ _) => before
                      | Err (NoSuchRow _) => before
                      | Err _ => before
                      | Ok (id, after) =>
                        let there := roomFound office way asked.room room found
                        addingSound time now office after asked id room before early there.left there.right fits none
                            few
                            (Sql.Add.onModelSaved _ way office after id ran)

theorem movedKeeps ∀ (time now: Instant) (office: Office) (way: Sql.Way) (id: BookingId) (to: Moving)
    (early: now ≤ time)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcomeAt now (() => moved id to)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match one: (bookingById id).first.means way office with
      | None => before
      | Some booking =>
        match found: (roomById to.room).first.means way.asked office with
          | None => before
          | Some room =>
            match fits: room.seats < booking.people with
              | True => before
              | False =>
                match none: (othersInTheWay id to.room to.starts to.ends).any.value office with
                  | True => before
                  | False =>
                    match few: ((othersToCome id booking.person now).total Sql.count).value office ≥ mostToCome with
                      | True => before
                      | False =>
                        match saved: (moving id to).apply office with
                          | Err (CheckFails _ _) => before
                          | Err (NoSuchRow _) => before
                          | Err _ => before
                          | Ok after =>
                            movingSound time now office after id to booking room before early
                              (bookingFound office way id booking one)
                              (roomFound office way.asked to.room room found)
                              fits
                              none
                              few
                              saved

theorem cancelledKeeps ∀ (time: Instant) (office: Office) (way: Sql.Way) (id: BookingId)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcome (() => cancelled id)) :=
  match saved: (removing id).apply office with
    | Err (CheckFails _ _) => before
    | Err (NoSuchRow _) => before
    | Err _ => before
    | Ok after => removingSound time office after id before saved

--| Whatever is asked, by a clock that isn't past `time`, the rules are kept.
theorem everyRequestKeeps ∀ (time now: Instant) (office: Office) (way: Sql.Way) (request: Request)
    (early: now ≤ time)
    (before: Sound time office):
    Sql.keeps (office => Sound time office) office way (Sql.outcomeAt now (() => respond request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps (office => Sound time office) office way (Sql.outcomeAt now (() => answer ())))
    (error => before)
    (
      Route.handles (asked => bookedKeeps time now office way asked early before),
      Route.handles ((id, to) => movedKeeps time now office way id to early before),
      Route.handles (id => Sql.keepsWithClock (cancelledKeeps time office way id before)),
      Route.handles ((room, day) => (listedReads room day).withClock.keeps before),
      Route.handles (wanted => (freeReads wanted).withClock.keeps before),
      ()
    )

--| A request that came, by the clock of the copy that took it, no later than `time`.
type Timely (time: Instant) = {
  now: Instant,
  request: Request,
  early: now ≤ time
}

--| After any requests, mixed in any way, all of which came by `time`, the rules hold.
theorem everyMixtureKeeps ∀ (time: Instant) (office: Office)
    (turns: List (Sql.Turn (Timely time)))
    (before: Sound time office):
    Sound time (Sql.mixed (asked => Sql.outcomeAt asked.now (() => respond asked.request)) office turns).now :=
  Sql.everyMixtureKeeps
    (office => Sound time office) _
    office
    turns
    (asked way now kept => everyRequestKeeps time asked.now now way asked.request asked.early kept)
    before

theorem emptySound ∀ (time: Instant) (rooms: List Room) (keyed: Rooms.table.Enforced { rooms, bookings = [] }):
    Sound time { rooms, bookings = [] } :=
  {
    tables = (byComputing, byComputing, byComputing, byComputing),
    apart = a none => Void.impossible none,
    clean = a none => Void.impossible none,
    seated = booking none => Void.impossible none,
    limited = person => byComputing
  }

theorem countedIs ∀ (person: PersonId) (time: Instant) (booking: Booking)
    (counted: 0 < counts person time booking):
    booking.person = person :=
  match same: booking.person == person with | True => DecEq.sound same

--| What `faults` asks of each booking are the right questions: if every answer
--| is the good one, the rules hold when the service starts.
theorem soundAtStart ∀ (office: Office) (now: Instant) (tables: Bookings.table.Enforced office)
    (apart: ∀ (b ∈ office.bookings) => (othersInRoom (BookingId b.id) b.room b.starts b.ends).any.value office = False)
    (clean: ∀ (b ∈ office.bookings) => b.cleaned = True
      → (othersInTheWay (BookingId b.id) b.room b.starts b.ends).any.value office = False)
    (seated: ∀ (b ∈ office.bookings) => (roomFor b).any.value office = True)
    (few: ∀ (b ∈ office.bookings) => (((toCome b.person now).total Sql.count).value office > mostToCome) = False):
    Sound now office :=
  {
    tables = tables,
    apart = a inA b inB sameRoom different =>
      clearOfOthers office (BookingId b.id) b.room b.starts b.ends a (apart b inB) inA sameRoom different,
    clean = a inA b inB sameRoom different either =>
      match either with
        | Inr isB =>
          cleanOf a b.starts b.ends
            (clearOfOthers office
              (BookingId b.id)
              b.room
              (b.starts.minus cleaning)
              (b.ends.plus cleaning)
              a
              (clean b inB isB)
              inA
              sameRoom
              different)
        | Inl isA =>
          apartEitherWay b a
            (cleanOf b a.starts a.ends
              (clearOfOthers office
                (BookingId a.id)
                a.room
                (a.starts.minus cleaning)
                (a.ends.plus cleaning)
                b
                (clean a inA isA)
                inB
                sameRoom.flipped
                (same => different same.flipped))),
    seated = booking there =>
      match found: (roomFor booking).rows office with
        | [] => Void.impossible (Bool.falseNotTrue (rewrite <- seated booking there, found))
        | [room, ..rest] =>
          let (isIt, enough) :=
            (roomById booking.room).whereSound
              ((Sql.atLeast booking.people).on .seats)
              office
              room
              (rewrite found then Inl byComputing)
          let (inRooms, its) := Rooms.table.all.whereSound ((Sql.is booking.room.value).on .id) office room isIt
          (
            room,
            inRooms,
            Sql.isSound .id booking.room.value room its,
            rewrite Sql.atLeastHoldsNat .seats booking.people room at enough then enough
          ),
    limited = person =>
      match some: 0 < office.bookings.sumBy (counts person now) with
        | False => arithmetic
        | True =>
          let (booking, there, counted) := List.sumByPositive office.bookings (counts person now) some
          let its := countedIs person now booking counted
          let few := few booking there
          rewrite its, toComeIs office person now at few then arithmetic
  }
