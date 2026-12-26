-- `Sql.Table.readAgain` for a read that isn't by the table's key: by a column
-- that is `.withUnique`, here one that may be null, and by the columns of a
-- `.withUniqueAll` (SW-8510). It is written as for the key.
import Std (Fail, List, Nat, Option, Result, Sql, Text, Throw, byDecision)

@[sql]
type Guest = { id: Nat, email: Option Text, visits: Nat }
@[sql]
type Seat = { id: Nat, row: Nat, number: Nat, price: Nat }
@[sql]
type Visit = { id: Nat, guest: Nat, seat: Nat }
type Theatre = { guests: List Guest, seats: List Seat, visits: List Visit }

--| Two guests can't have one email. Any number of them may have none.
def Guests.table: Sql.Table Theatre Guest := Sql.table .guests (key := .id) |> .withUnique .email

--| A row has one seat of a number.
def Seats.table: Sql.Table Theatre Seat := Sql.table .seats (key := .id) |> .withUniqueAll (.row, .number)
def Visits.table: Sql.Table Theatre Visit := Sql.table .visits (key := .id) |> .withMade .id

def guestBy (email: Option Text): Sql.Query Theatre Guest := Guests.table.all |> .whereIs .email email
def seatAt (row number: Nat): Sql.Query Theatre Seat := Seats.table.all |> .whereIs .row row |> .whereIs .number number
def visitOf (guest seat: Nat): Sql.Add Theatre := Visits.table.add (id => { id, guest, seat })

--| What the seat cost before the visit was written down, and after.
def visited (email: Option Text) (row number: Nat): {Sql Theatre, Fail, Throw Text} (Nat, Nat) := Sql.transaction (() =>
  let Some guest := (guestBy email).first.fetch else Throw.throw "no guest"
  let Some seat := (seatAt row number).first.fetch else Throw.throw "no seat"
  match (visitOf guest.id seat.id).save with
    | Err _ => Throw.throw "refused"
    | Ok _ =>
      let Some same := (guestBy email).first.fetch else Throw.throw "gone"
      let Some again := (seatAt row number).first.fetch else Throw.throw "gone"
      (guest.visits + seat.price, same.visits + again.price))

--| Neither row was gone at its second read, and both held the same numbers.
def alike (left: Theatre) (answer: Result (Result (Nat, Nat) Text) Text): Prop := match answer with
  | Ok (Ok (before, after)) => before = after
  | Ok (Err why) => why ≠ "gone"
  | _ => Unit

type Apart (theatre: Theatre): Prop = {
  guests: Guests.table.Keyed theatre,
  seats: Seats.table.Keyed theatre
}

--| The visit is a row of another table, so each second read is a rewrite.
theorem visitedAlike ∀ (theatre: Theatre) (way: Sql.Way) (email: Option Text) (row number: Nat)
    (apart: Apart theatre):
    Sql.keepsAnswering (theatre => Apart theatre) alike theatre way (Sql.outcome (() => visited email row number)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match foundGuest: (guestBy email).first.means way theatre with
      | None => (apart, byDecision)
      | Some guest =>
        match foundSeat: (seatAt row number).first.means way.asked theatre with
          | None => (apart, byDecision)
          | Some seat =>
            match ran: (visitOf guest.id seat.id).onModel way.asked.asked theatre with
              | Err _ => (apart, byDecision)
              | Ok (key, after) =>
                let written :=
                  (visitOf guest.id seat.id).savedIs theatre key after (Sql.Add.onModelSaved _ _ theatre after key ran)
                let guests: after.guests = theatre.guests := rewrite written
                let seats: after.seats = theatre.seats := rewrite written
                let kept: Apart after :=
                  { guests = rewrite guests then apart.guests, seats = rewrite seats then apart.seats }
                rewrite Sql.Table.readAgain apart.guests foundGuest, Sql.Table.readAgain apart.seats foundSeat then
                  (kept, byComputing)

-- What is found by computing, one kind of query at a time.

--| By a column that may be null, whatever is asked for. Where that is `None`,
--| neither read finds a guest, though many may have no email.
theorem guestTwice ∀ (theatre: Theatre) (way other: Sql.Way) (email: Option Text) (keyed: Guests.table.Keyed theatre):
    (guestBy email).first.means other theatre = (guestBy email).first.means way theatre :=
  Sql.Table.readAgain keyed byComputing

--| By two columns that are unique together, in the other order, and with a
--| condition more.
theorem seatTwice ∀ (theatre: Theatre) (way other: Sql.Way) (row number most: Nat) (keyed: Seats.table.Keyed theatre):
    let cheap := Seats.table.all.whereIs .number number |> .where .price (Sql.atMost most) |> .whereIs .row row
    cheap.first.means other theatre = cheap.first.means way theatre :=
  Sql.Table.readAgain keyed byComputing

--| [`Sql.Table.firstByKey`] says the same with no first read in scope.
theorem seatEitherWay ∀ (theatre: Theatre) (way other: Sql.Way) (row number: Nat) (keyed: Seats.table.Keyed theatre):
    (seatAt row number).first.means way theatre = (seatAt row number).first.means other theatre :=
  Seats.table.firstByKey (seatAt row number) way other keyed

--| For a table that isn't written out, the key is given by a proof.
theorem anyTwice ∀ (table: Sql.Table Theatre Guest)
    (isKey: table.key = Sql.unique .id)
    (theatre: Theatre) (way other: Sql.Way) (id: Nat) (keyed: table.Keyed theatre):
    (table.all.whereIs .id id).first.means other theatre = (table.all.whereIs .id id).first.means way theatre :=
  Sql.Table.readAgain keyed byComputing [finds := table.findsOneByKey .id id isKey]
