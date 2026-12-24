-- What holds of the building's bookings whatever is asked of the service.
namespace Desk.Rules
import Desk (
  Booking,
  Bookings,
  Building,
  book,
  bookingById,
  cancel,
  inTheWay,
  inTheWayOf,
  move,
  newPerson,
  newRoom,
  roomById
)
import Desk.Service (Ask, Times, booked, moved, respond)
import Std (Bool, Clock, Fail, FieldOf, Http, Instant, List, Nat, Option, Sql, Text, Throw, Void)
import Std.Http (ApiError, Request, Response)
import Std.Sql.Clash (Missing, Taken)

--| Two bookings of one room that share a moment: each starts before the other
--| ends.
def Booking.Overlaps (a b: Booking): Prop := a.room = b.room ∧ a.starts < b.ends ∧ b.starts < a.ends

--| What the service promises of its bookings: each ends after it starts, no
--| two overlap, and no two have one number. The last is the table's key, which
--| the database keeps; a rule on the model has to say it for itself, or `apart`
--| would say nothing of two rows with one number.
type Promise (building: Building): Prop = {
  ordered: ∀ (b ∈ building.bookings) => b.starts < b.ends,
  apart: ∀ (a b ∈ building.bookings) => a.id ≠ b.id → ¬Booking.Overlaps a b,
  numbered: ∀ (a b ∈ building.bookings) => a.id = b.id → a = b
}

theorem emptyKept: Promise ({ rooms = [], people = [], bookings = [] }: Building) := {
  ordered = b none => Void.impossible none,
  apart = a none => Void.impossible none,
  numbered = a none => Void.impossible none
}

--| A row passes "not at most `moment`" exactly when the column is later.
theorem endsLater ∀ (of: FieldOf row Instant) (moment: Instant) (r: row):
    ((Sql.atMost moment).on of).not.holds r = (moment.sinceEpoch < (of.get r).sinceEpoch) :=
  cases

theorem isHolds ∀ (of: FieldOf row Nat) (x: Nat) (r: row) (same: of.get r = x): ((Sql.is x).on of).holds r = True :=
  rewrite Sql.isHoldsNat of x r, same then Nat.equalRefl x

theorem isNotHolds ∀ (of: FieldOf row Nat) (x: Nat) (r: row)
    (other: of.get r ≠ x):
    ((Sql.is x).on of).not.holds r = True :=
  let holds: ((Sql.is x).on of).not.holds r = !(of.get r == x) := cases
  rewrite holds, (Nat.equalReadsFalse (of.get r) x).backward other

--| A booking of the room that shares a moment with the time asked for is in
--| the way.
theorem inTheWayFinds ∀ (building: Building) (room: Nat) (starts ends: Instant) (b: Booking)
    (member: b ∈ building.bookings)
    (same: b.room = room)
    (early: b.starts < ends)
    (late: starts < b.ends):
    b ∈ (inTheWay room starts ends).rows building :=
  let begins: ((Sql.atLeast ends).not.on (.starts)).holds b = True :=
    rewrite Sql.notAtLeastHoldsInstant (.starts) ends b then ((Instant.lessIsMicros b.starts ends).forward early)
  let finishes: ((Sql.atMost starts).not.on (.ends)).holds b = True :=
    rewrite endsLater (.ends) starts b then ((Instant.lessIsMicros starts b.ends).forward late)
  List.memFilterIntro _ _
    (List.memFilterIntro _ _ (List.memFilterIntro _ _ member begins) finishes)
    (isHolds (.room) room b same)

--| When nothing is in the way, no booking of the room shares a moment with
--| the time asked for.
theorem clear ∀ (building: Building) (room: Nat) (starts ends: Instant)
    (none: (inTheWay room starts ends).rows building = []):
    ∀ (b ∈ building.bookings) => b.room = room → ¬(b.starts < ends ∧ starts < b.ends) :=
  b member same (early, late) =>
    let found := inTheWayFinds building room starts ends b member same early late
    Void.impossible (rewrite none at found then found)

--| The same for a booking that is to move, which isn't in its own way.
theorem clearOf ∀ (building: Building) (id room: Nat) (starts ends: Instant)
    (none: (inTheWayOf id room starts ends).rows building = []):
    ∀ (b ∈ building.bookings) => b.id ≠ id → b.room = room → ¬(b.starts < ends ∧ starts < b.ends) :=
  b member other same (early, late) =>
    let found :=
      List.memFilterIntro _ _
        (inTheWayFinds building room starts ends b member same early late)
        (isNotHolds (.id) id b other)
    Void.impossible (rewrite none at found then found)

theorem bookKept ∀ (building after: Building) (room person: Nat) (starts ends: Instant) (note: Option Text)
    (made: Instant) (id: Nat)
    (before: Promise building)
    (ordered: starts < ends)
    (none: (inTheWay room starts ends).rows building = [])
    (done: (book room person starts ends note made).Allows building (Ok (id, after))):
    Promise after :=
  let isNew: ∀ (b ∈ building.bookings) => b.id ≠ id :=
    Sql.Made.insertNew { table = Bookings.table, column = Sql.column (.id) } _ building after id done
  rewrite (book room person starts ends note made).savedIs building id after done then
    {
      ordered = b member =>
        match member with
          | Inl isNew => rewrite <- isNew then ordered
          | Inr old => before.ordered b old,
      apart = a inA b inB differ (same, early, late) =>
        match inA, inB with
          | Inl newA, Inl newB => Void.impossible (differ (rewrite <- newA, <- newB))
          | Inl newA, Inr oldB =>
            clear building room starts ends none b oldB (rewrite <- newA at same then same.flipped) (
              rewrite <- newA at late then late,
              rewrite <- newA at early then early
            )
          | Inr oldA, Inl newB => clear building room starts ends none a oldA (rewrite <- newB at same then same) (
            rewrite <- newB at early then early,
            rewrite <- newB at late then late
          )
          | Inr oldA, Inr oldB => before.apart a oldA b oldB differ (same, early, late),
      numbered = a inA b inB same =>
        match inA, inB with
          | Inl newA, Inl newB => rewrite <- newA, <- newB
          | Inl newA, Inr oldB => Void.impossible (isNew b oldB (rewrite <- newA at same then same.flipped))
          | Inr oldA, Inl newB => Void.impossible (isNew a oldA (rewrite <- newB at same then same))
          | Inr oldA, Inr oldB => before.numbered a oldA b oldB same
    }

theorem cancelKept ∀ (building after: Building) (id: Nat)
    (before: Promise building)
    (done: (cancel id).apply building = Ok after):
    Promise after :=
  rewrite (cancel id).savedIs building after done then
    {
      ordered = b member => before.ordered b (List.memFilter _ _ member).left,
      apart = a inA b inB => before.apart a (List.memFilter _ _ inA).left b (List.memFilter _ _ inB).left,
      numbered = a inA b inB => before.numbered a (List.memFilter _ _ inA).left b (List.memFilter _ _ inB).left
    }

--| A booking after a move is the one that moved, at its new times, or another
--| as it was.
theorem movedOrOld ∀ (building after: Building) (id: Nat) (starts ends: Instant) (booking: Booking)
    (before: Promise building)
    (member: booking ∈ building.bookings)
    (itsId: booking.id = id)
    (done: (move id starts ends).apply building = Ok after):
    ∀ (b ∈ after.bookings) => b = { booking | starts, ends } ∨ (b ∈ building.bookings ∧ b.id ≠ id) :=
  rewrite (move id starts ends).savedIs building after done then
    (b inB =>
      match List.memMapIf _ _ _ b inB with
        | (old, was, Inl (isIt, same)) =>
          let theOne: old = booking :=
            before.numbered old was booking member (rewrite Sql.isSound (.id) id old isIt, itsId)
          Inl (rewrite same, theOne)
        | (old, was, Inr (fails, same)) =>
          let other: old.id ≠ id := isIt =>
            Bool.falseNotTrue (rewrite isHolds (.id) id old isIt at fails then fails.flipped)
          Inr (rewrite same then Both was other))

--| Moving a booking keeps the promise when nothing else is in the way there.
theorem moveKept ∀ (building after: Building) (id: Nat) (starts ends: Instant) (booking: Booking)
    (before: Promise building)
    (ordered: starts < ends)
    (member: booking ∈ building.bookings)
    (itsId: booking.id = id)
    (none: (inTheWayOf id booking.room starts ends).rows building = [])
    (done: (move id starts ends).apply building = Ok after):
    Promise after :=
  let either := movedOrOld building after id starts ends booking before member itsId done
  {
    ordered = b inB =>
      match either b inB with
        | Inl moved => rewrite moved then ordered
        | Inr (was, _) => before.ordered b was,
    apart = a inA b inB differ (same, early, late) =>
      match either a inA, either b inB with
        | Inl movedA, Inl movedB => differ (rewrite movedA, movedB)
        | Inl movedA, Inr (wasB, otherB) =>
          clearOf building id booking.room starts ends none b wasB otherB (rewrite movedA at same then same.flipped) (
            rewrite movedA at late then late,
            rewrite movedA at early then early
          )
        | Inr (wasA, otherA), Inl movedB =>
          clearOf building id booking.room starts ends none a wasA otherA (rewrite movedB at same then same) (
            rewrite movedB at early then early,
            rewrite movedB at late then late
          )
        | Inr (wasA, _), Inr (wasB, _) => before.apart a wasA b wasB differ (same, early, late),
    numbered = a inA b inB same =>
      match either a inA, either b inB with
        | Inl movedA, Inl movedB => rewrite movedA, movedB
        | Inl movedA, Inr (_, otherB) => Void.impossible (otherB (rewrite <- same, movedA then itsId))
        | Inr (_, otherA), Inl movedB => Void.impossible (otherA (rewrite same, movedB then itsId))
        | Inr (wasA, _), Inr (wasB, _) => before.numbered a wasA b wasB same
  }

--| Rooms and people come and go without touching the bookings.
theorem roomKept ∀ (building after: Building) (name: Text) (seats floor id: Nat)
    (before: Promise building) (done: (newRoom name seats floor).Allows building (Ok (id, after))):
    Promise after :=
  rewrite (newRoom name seats floor).savedIs building id after done then
    { ordered = before.ordered, apart = before.apart, numbered = before.numbered }

theorem personKept ∀ (building after: Building) (email: Text) (id: Nat)
    (before: Promise building) (done: (newPerson email).Allows building (Ok (id, after))):
    Promise after :=
  rewrite (newPerson email).savedIs building id after done then
    { ordered = before.ordered, apart = before.apart, numbered = before.numbered }

--| Booking a room keeps the promise, whatever other requests do meanwhile.
theorem bookedKeeps ∀ (building: Building) (way: Sql.Way) (now: Instant) (room: Nat) (ask: Ask)
    (before: Promise building):
    Sql.keeps (now => Promise now) building way (() =>
      Clock.fixed now (() => Fail.toResult (() => Throw.toResult (() => booked room ask)))) :=
  match ordered: ask.starts < ask.ends with
    | False => before
    | True =>
      match Sql.Closed.aroundIs with
        | Witness closed same =>
          rewrite same then
            match (roomById room).first.means way building with
              | None => before
              | Some _ =>
                match found: (inTheWay room ask.starts ask.ends).first.means way building with
                  | Some _ => before
                  | None =>
                    match ran: (book room ask.person.toNat ask.starts ask.ends ask.note now).onModel way building with
                      | Ok (id, after) =>
                        bookKept building after room ask.person.toNat ask.starts ask.ends ask.note now id before
                            ordered.read
                            (Sql.Query.firstNone (inTheWay room ask.starts ask.ends) way building found)
                            (Sql.Add.onModelSaved _ way building after id ran)
                      | Err (Missing _ _ _) => before
                      | Err _ => before

--| And so does moving a booking.
theorem movedKeeps ∀ (building: Building) (way: Sql.Way) (now: Instant) (id: Nat) (times: Times)
    (before: Promise building):
    let service: () → {Throw ApiError, Fail, Clock, Sql Building} Response := () => moved id times
    Sql.keeps (now => Promise now) building way (() =>
      Clock.fixed now (() => Fail.toResult (() => Throw.toResult service))) :=
  match ordered: times.starts < times.ends with
    | False => before
    | True =>
      match Sql.Closed.aroundIs with
        | Witness closed same =>
          rewrite same then
            match its: (bookingById id).first.means way building with
              | None => before
              | Some booking =>
                match found: (inTheWayOf id booking.room times.starts times.ends).first.means way building with
                  | Some _ => before
                  | None =>
                    match ran: (move id times.starts times.ends).apply building with
                      | Err _ => before
                      | Ok after =>
                        let (member, isIt) :=
                          List.memFilter _ _ (Sql.Query.firstFrom (bookingById id) way building booking its)
                        moveKept building after id times.starts times.ends booking before ordered.read member
                          (Sql.isSound (.id) id booking isIt)
                          (Sql.Query.firstNone (inTheWayOf id booking.room times.starts times.ends) way building found)
                          ran

--| Whatever is asked of the service, the promise is kept, with other requests
--| using the database too.
theorem everyRequestKeeps ∀ (building: Building) (way: Sql.Way) (now: Instant) (request: Request)
    (before: Promise building):
    Sql.keeps (now => Promise now) building way (() =>
      Clock.fixed now (() => Fail.toResult (() => Throw.toResult (() => respond request)))) :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, Clock, Sql Building} Response := () => answer ()
      Sql.keeps (now => Promise now) building way (() =>
        Clock.fixed now (() => Fail.toResult (() => Throw.toResult service))))
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (new =>
          match ran: (newRoom new.name new.seats.toNat new.floor.toNat).onModel way building with
            | Ok (id, after) =>
              roomKept building after new.name new.seats.toNat new.floor.toNat id before
                (Sql.Add.onModelSaved _ way building after id ran)
            | Err (Taken _) => before
            | Err _ => before)
        (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.onKeeps _ _ _ _ _
        (new =>
          match ran: (newPerson new.email).onModel way building with
            | Ok (id, after) =>
              personKept building after new.email id before (Sql.Add.onModelSaved _ way building after id ran)
            | Err (Taken _) => before
            | Err _ => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((room, ask) => bookedKeeps building way now room ask before) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _
        ((room, day) =>
          match Sql.Closed.aroundIs with
            | Witness closed same =>
              rewrite same then
                match (roomById room).first.means way building with
                  | None => before
                  | Some _ => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id =>
          match ran: (cancel id).apply building with
            | Ok after => cancelKept building after id before ran
            | Err _ => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, times) => movedKeeps building way now id times before) (error refused =>
        before),
      Http.Route.fixedKeeps _ _ _ _ _
        (match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.onKeeps _ _ _ _ _
        ((from, to) =>
          match from, to with
            | Some from, Some to =>
              match from < to with
                | True => before
                | False => before
            | _, _ => before)
        (error refused => before),
      ()
    )

--| However many requests come, each at a time of its own, and however the
--| things they do to the database fall between one another, every booking ends
--| after it starts and no two of one room overlap.
theorem everyMixtureKeeps ∀ (building: Building) (turns: List (Sql.Turn (Instant, Request)))
    (before: Promise building):
    Promise
      (Sql.mixed
        ((now, request) => () => Clock.fixed now (() => Fail.toResult (() => Throw.toResult (() => respond request))))
        building
        turns).now :=
  Sql.everyMixtureKeeps
    (now => Promise now) _
    building
    turns
    ((now, request) way current => everyRequestKeeps current way now request)
    before
