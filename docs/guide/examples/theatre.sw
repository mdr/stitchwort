-- Chapter 14: seats held until a moment. Times read by different requests
-- don't come in the order of their transactions, so a rule that is kept by
-- comparing them isn't kept. First the design that sells a seat twice, then
-- the one that can't, and its proof. One evening, one table, one seat to a
-- hold: only what the clock has to do with is here.
import Std (Clock, Date, Duration, Fail, Http, Instant, Json, List, Nat, Option, Result, Sql, Throw)
import Std.Http (ApiError, Response, Status)

-- begin tables
--| A seat set aside until a moment, or sold: then `until` is `None`.
@[sql]
type Hold = { id: Nat, until: Option Instant }

type Theatre = { holds: List Hold }

def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id

--| How many seats there are.
def seats: Nat := 2

--| Holds a seat for ten minutes.
def hold (now: Instant): Sql.Add Theatre :=
  Holds.table.add (id => { id, until = Some (now.plus (Duration.ofMinutes 10)) })

--| Saves the hold, and answers its number.
def held (now: Instant): {Sql Theatre, Fail, Throw ApiError} Response := match (hold now).save with
  | Ok id => Http.created [codec := Json.digits] id
  | Err _ => Http.refuse Status.conflict "not_held" "the seat could not be held"
-- end tables

-- begin trap
--| Sold, or still held at `now`.
def takenAt (now: Instant): Sql.Condition Hold := (Sql.isNull.on .until).or ((Sql.moreThan (Some now)).on .until)

--| WRONG: a hold that has run out for this request may not have for another.
def bookedByClock (): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    if (Holds.table.all |> .whereThat (takenAt now)).total Sql.count |> .fetch ≥ seats then
      Http.refuse Status.conflict "full" "no seat is free"
    held now)

--| WRONG, for the same reason: pays for a hold that hasn't run out.
def paidByClock (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let running := ((Sql.is id).on .id).and ((Sql.moreThan (Some (Clock.now ()))).on .until)
  match (Holds.table.setExistingThat [Sql.to .until None] running).save with
    | Ok _ => Http.noContent
    | Err _ => Http.refuse Status.notFound "no_hold" "that hold has run out"
-- end trap

-- begin kept
--| Gives up the holds that have run out.
def release (now: Instant): Sql.Write Theatre := Holds.table.delete .until (Sql.atMost (Some now))

--| Every hold there is: sold, running, or run out and not yet given up.
def holds: Sql.One Theatre Nat := Holds.table.all.total Sql.count

def booked (): {Clock, Sql Theatre, Fail, Throw ApiError} Response :=
  let now := Clock.now ()
  Sql.transaction (busy := Http.busy) (() =>
    match (release now).save with
      | Err _ => Http.refuse Status.conflict "not_released" "the old holds could not be given up"
      | Ok _ =>
        if holds.fetch ≥ seats then Http.refuse Status.conflict "full" "no seat is free"
        held now)

--| Makes a hold a sale. It reads no clock: a hold that is there can be paid.
def pay (id: Nat): Sql.Write Theatre := Holds.table.setExisting [Sql.to .until None] .id (Sql.is id)

def paid (id: Nat): {Sql Theatre, Fail, Throw ApiError} Response := match (pay id).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.notFound "no_hold" "that hold was given up"
-- end kept

-- begin tests
type Ask = | Book | Pay (id: Nat)

def byClock: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response
  | Book => bookedByClock ()
  | Pay id => paidByClock id

def answer: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response
  | Book => booked ()
  | Pay id => paid id

def ten: Instant := Instant.at (Date.of 2026 12 24) 10 0 0
def before: Instant := ten.minus (Duration.ofSeconds 1)
def after: Instant := ten.plus (Duration.ofSeconds 1)

--| One seat is sold, and the other held until ten o'clock.
def evening: Theatre := { holds = [{ id = 1, until = None }, { id = 2, until = Some ten }] }

--| A booking that read the clock just after ten and a payment that read it
--| just before, in every order the two can fall in: the most seats then
--| sold or held.
def most (service: Ask → {Clock, Sql Theatre, Fail, Throw ApiError} Response): Option Nat :=
  Sql.everyOrder ((now, ask) => Sql.outcomeAt now (() => service ask)) evening [(after, Book), (before, Pay 2)]
    |> .map (mixture => (mixture.now.holds.filter (takenAt after).holds).length)
    |> .maximum

test "by the clock, two seats are sold three times" := most byClock == Some 3

test "with the holds given up first, two seats are two in every order" := most answer == Some 2
-- end tests

-- begin rule
--| There are never more seats sold and held than there are. A hold that has
--| run out counts until it is given up, so there is no clock in this.
def Theatre.Fits (theatre: Theatre): Prop := theatre.holds.length ≤ seats

--| Giving up holds leaves no more than there were, whatever the time.
theorem releaseFits ∀ (theatre after: Theatre) (now: Instant) (fits: theatre.Fits)
    (done: (release now).apply theatre = Ok after):
    after.Fits :=
  rewrite (release now).savedIs theatre after done then arithmetic [List.lengthFilterLe theatre.holds _]

--| One more hold fits when the count was below the seats.
theorem holdFits ∀ (theatre after: Theatre) (now: Instant) (id: Nat)
    (free: (holds.value theatre ≥ seats) = False) (done: (hold now).Allows theatre (Ok (id, after))):
    after.Fits :=
  rewrite (hold now).savedIs theatre id after done then arithmetic

--| A sale is a hold as before.
theorem payFits ∀ (theatre after: Theatre) (id: Nat) (fits: theatre.Fits)
    (done: (pay id).apply theatre = Ok after):
    after.Fits :=
  rewrite (pay id).savedIs theatre after done then arithmetic [List.lengthMap theatre.holds _]
-- end rule

-- begin rule-keeps
--| A booking keeps the rule, whatever its clock says.
theorem bookedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now booked) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match released: (release now).apply theatre with
          | Err clash => fits
          | Ok left =>
            match full: holds.value left ≥ seats with
              | True => fits
              | False =>
                match ran: (hold now).onModel way left with
                  | Ok (id, after) => holdFits left after now id full (Sql.Add.onModelSaved _ way left after id ran)
                  | Err clash => fits

--| And so does a payment.
theorem paidKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (id: Nat) (fits: theatre.Fits):
    Sql.keeps Theatre.Fits theatre way (Sql.outcomeAt now (() => paid id)) :=
  match saved: (pay id).apply theatre with
    | Ok after => payFits theatre after id fits saved
    | Err clash => fits
-- end rule-keeps

-- begin rule-mixture
--| However many bookings and payments come, however they fall between one
--| another, and whatever the clock says to each, the seats sold and held fit.
theorem everyMixtureFits ∀ (theatre: Theatre) (turns: List (Sql.Turn (Instant, Ask))) (fits: theatre.Fits):
    (Sql.mixed ((now, ask) => Sql.outcomeAt now (() => answer ask)) theatre turns).now.Fits :=
  Sql.everyMixtureKeeps Theatre.Fits _ theatre turns
    ((now, ask) way theatre fits =>
      match ask with
        | Book => bookedKeeps theatre way now fits
        | Pay id => paidKeeps theatre way now id fits)
    fits

--| So at any moment the seats sold or still held are no more than there are.
theorem neverOversold ∀ (theatre: Theatre) (now: Instant) (fits: theatre.Fits):
    (theatre.holds.filter (takenAt now).holds).length ≤ seats :=
  arithmetic [List.lengthFilterLe theatre.holds _]

--| A theatre with no holds is one to start from.
theorem emptyFits: ({ holds = [] }: Theatre).Fits := arithmetic
-- end rule-mixture
