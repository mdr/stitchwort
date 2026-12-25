-- A rule about a sum: no coach has more seats booked than it has. The handler
-- asks the database for the sum and the rule is written with `List.sumBy`;
-- `Sql.Query.sumWhereIs` says the two are one number, and `addSum`, `setSum`
-- and `deleteSumLe` say what a write does to it.
import Std (Bool, Fail, Int, List, Nat, Option, Result, Sql, Throw)

@[sql]
type Coach = { id: Nat, seats: Nat }

@[sql]
type Booking = { id: Nat, coach: Nat, seats: Nat }

type Depot = { coaches: List Coach, bookings: List Booking }

def Coaches.table: Sql.Table Depot Coach := Sql.table .coaches (key := .id)
def Bookings.table: Sql.Table Depot Booking := Sql.table .bookings (key := .id) |> .withMade .id

type Refusal = | NoSuchCoach | Full | NotSaved

def coachById (id: Nat): Sql.Query Depot Coach := Coaches.table.all |> .whereIs .id id

--| The seats booked on a coach, added up by the database.
def seatsTaken (coach: Nat): Sql.One Depot Int :=
  Bookings.table.all |> .whereIs .coach coach |> .total (Sql.the .seats).sumOrZero

def book (coach seats: Nat): Sql.Add Depot := Bookings.table.add (id => { id, coach, seats })
def cancel (id: Nat): Sql.Write Depot := Bookings.table.delete .id (Sql.is id)

--| Books seats on a coach, if that many are free.
def booked (coach seats: Nat): {Sql Depot, Fail, Throw Refusal} Nat := Sql.transaction (() =>
  match (coachById coach).first.fetch with
    | None => Throw.throw NoSuchCoach
    | Some found =>
      if (seatsTaken coach).fetch + seats.toInt > found.seats.toInt then Throw.throw Full
      match (book coach seats).save with
        | Ok id => id
        | Err _ => Throw.throw NotSaved)

--| The seats a booking takes on a coach: none, when it is for another.
def seatsOn (coach: Nat) (booking: Booking): Nat := if booking.coach == coach then booking.seats else 0

--| No coach has more seats booked than it has.
type Roomy (depot: Depot): Prop = {
  room: ∀ (coach ∈ depot.coaches) => depot.bookings.sumBy (seatsOn coach.id) ≤ coach.seats,
  keyed: Coaches.table.Keyed depot
}

--| What the database answers is the sum the rule speaks of.
theorem takenIs ∀ (coach: Nat) (depot: Depot):
    (seatsTaken coach).value depot = (depot.bookings.sumBy (seatsOn coach)).toInt :=
  Bookings.table.all.sumWhereIs .coach coach .seats depot

--| A booking adds its seats to its own coach's sum, and nothing to another's.
theorem bookRoomy ∀ (depot after: Depot) (coach: Coach) (number seats id: Nat)
    (before: Roomy depot)
    (there: coach ∈ depot.coaches)
    (its: coach.id = number)
    (free: depot.bookings.sumBy (seatsOn number) + seats ≤ coach.seats)
    (done: (book number seats).Allows depot (Ok (id, after))):
    Roomy after :=
  let coaches: after.coaches = depot.coaches := rewrite (book number seats).savedIs depot id after done
  {
    room = each listed =>
      let member: each ∈ depot.coaches := rewrite <- coaches then listed
      let added := Bookings.table.addSum (seatsOn each.id) done
      match same: number == each.id with
        | True =>
          let isIt: coach = each :=
            Coaches.table.sameRow .id before.keyed there member arithmetic byComputing byComputing
          rewrite <- its, isIt at free then arithmetic
        | False => arithmetic [before.room each member],
    keyed = rewrite (book number seats).savedIs depot id after done then before.keyed
  }

--| Cancelling only makes the sums smaller.
theorem cancelRoomy ∀ (depot after: Depot) (id: Nat)
    (before: Roomy depot)
    (done: (cancel id).apply depot = Ok after):
    Roomy after :=
  let coaches: after.coaches = depot.coaches := rewrite (cancel id).savedIs depot after done
  {
    room = each member =>
      arithmetic [
        Bookings.table.deleteSumLe .id (Sql.is id) (seatsOn each.id) done,
        before.room each (rewrite <- coaches then member)
      ],
    keyed = rewrite (cancel id).savedIs depot after done then before.keyed
  }

--| Booking on any coach keeps the rule, with other requests using the database
--| too: what was free by the database's sum was free by the rule's.
theorem bookedKeeps ∀ (depot: Depot) (way: Sql.Way) (number seats: Nat)
    (before: Roomy depot):
    Sql.keeps (depot => Roomy depot) depot way (Sql.outcome (() => booked number seats)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (coachById number).first.means way depot with
          | None => before
          | Some coach =>
            match full: (seatsTaken number).value depot + seats.toInt > coach.seats.toInt with
              | True => before
              | False =>
                match ran: (book number seats).onModel way depot with
                  | Err _ => before
                  | Ok (id, after) =>
                    let (there, isIt) :=
                      Coaches.table.all.whereSound
                        ((Sql.is number).on .id)
                        depot
                        coach
                        (Sql.Query.firstFrom (coachById number) way depot coach found)
                    bookRoomy depot after coach number seats id before there
                      (Sql.isSound .id number coach isIt)
                      (arithmetic [takenIs number depot])
                      (Sql.Add.onModelSaved _ way depot after id ran)

-- The sum exactly, where a rule needs more than that it is no larger.

--| Cancelling a booking takes just its seats off the sum.
theorem cancelTakesOff ∀ (depot after: Depot) (booking: Booking) (coach: Nat) (keyed: Bookings.table.Keyed depot)
    (there: booking ∈ depot.bookings)
    (done: (cancel booking.id).apply depot = Ok after):
    after.bookings.sumBy (seatsOn coach) + seatsOn coach booking = depot.bookings.sumBy (seatsOn coach) :=
  Bookings.table.deleteSum .id (seatsOn coach) keyed there byComputing byComputing done

def resize (id seats: Nat): Sql.Write Depot := Bookings.table.set [Sql.to .seats seats] .id (Sql.is id)

--| A booking made larger or smaller changes the sum by the difference.
theorem resizeChanges ∀ (depot after: Depot) (booking: Booking) (seats: Nat) (keyed: Bookings.table.Keyed depot)
    (there: booking ∈ depot.bookings)
    (done: (resize booking.id seats).apply depot = Ok after):
    after.bookings.sumBy .seats + booking.seats = depot.bookings.sumBy .seats + seats :=
  Bookings.table.setSum .id .seats keyed there byComputing byComputing done

--| The same by writing the whole row again.
theorem replaceChanges ∀ (depot after: Depot) (booking new: Booking) (keyed: Bookings.table.Keyed depot)
    (there: booking ∈ depot.bookings)
    (sameRow: Bookings.table.key.clash booking new = True)
    (done: (Bookings.table.change new).apply depot = Ok after):
    after.bookings.sumBy .seats + booking.seats = depot.bookings.sumBy .seats + new.seats :=
  Bookings.table.changeSum .seats keyed there sameRow done

--| Moving bookings to another coach leaves the seats booked in all.
theorem moveKeeps ∀ (depot after: Depot) (old new: Nat)
    (done: (Bookings.table.set [Sql.to .coach new] .coach (Sql.is old)).apply depot = Ok after):
    after.bookings.sumBy .seats = depot.bookings.sumBy .seats :=
  Bookings.table.setSumSame .coach (Sql.is old) .seats (booking there => byComputing) done

--| How many bookings a coach has is a sum too, of 1 for each.
theorem countIs ∀ (coach: Nat) (depot: Depot):
    ((Bookings.table.all.whereIs .coach coach).total Sql.count).value depot
      = depot.bookings.sumBy (booking => if booking.coach == coach then 1 else 0) :=
  Bookings.table.all.countWhereIs .coach coach depot

--| The seats of the large bookings, for a condition that isn't `whereIs`.
theorem largeIs ∀ (least: Nat) (depot: Depot):
    ((Bookings.table.all.where .seats (Sql.atLeast least)).total (Sql.the .seats).sumOrZero).value depot
      = (depot.bookings.sumBy (booking => if least ≤ booking.seats then booking.seats else 0)).toInt :=
  Bookings.table.all.sumWhere
    ((Sql.atLeast least).on .seats)
    (booking => least ≤ booking.seats) .seats
    depot
    (Sql.atLeastHoldsNat .seats least)
