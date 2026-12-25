-- Handlers that only read keep every rule (`Sql.OnlyReads`), and that they only
-- read is a line: with no transaction, with one at the end, with one in the
-- middle and with two; with refusals before and after, and with a `match` on
-- what was read. sql-keeps-loop.sw is for a handler that reads in a loop.
import Std (Clock, Date, Fail, Http, Instant, Int, List, Nat, Option, Sql, Text, Throw)
import Std.Http (ApiError, Status)

--| A performance, and how many seats the room has.
@[sql]
type Show = { id: Nat, title: Text, starts: Instant, seats: Nat }

--| Seats set aside for a customer until a moment; once paid, for good (`None`).
@[sql]
type Hold = { id: Nat, show: Nat, seats: Nat, until: Option Instant }

type Theatre = { shows: List Show, holds: List Hold }

def Theatre.showOf: Sql.Link Theatre Hold Show := Sql.link .holds .show (to := .shows) (key := .id)

def Shows.table: Sql.Table Theatre Show :=
  Sql.table .shows (key := .id) |> .withMade .id |> .referredToBy Theatre.showOf
def Holds.table: Sql.Table Theatre Hold := Sql.table .holds (key := .id) |> .withMade .id |> .refersBy Theatre.showOf

def showById (id: Nat): Sql.Query Theatre Show := Shows.table.all |> .whereIs .id id

--| The shows of a day, the earliest first.
def showsOn (day: Date): Sql.Ordered Theatre Show Show :=
  Shows.table.all
    |> .where .starts (Sql.atLeast (Instant.at day 0 0 0))
    |> .where .starts (Sql.lessThan (Instant.at (day.addDays 1) 0 0 0))
    |> .orderBy .starts
    |> .thenBy (Sql.ascending .id)

--| The seats of each show that are paid for or still held at `now`.
def heldAt (now: Instant): Sql.Groups Theatre Nat Int :=
  Holds.table.all
    |> .whereThat ((Sql.isNull.on .until).or ((Sql.moreThan (Some now)).on .until))
    |> .groupBy (Sql.the .show) (Sql.the .seats).sumOrZero

--| A refusal, a look at the clock, two reads in one transaction, and an answer
--| made of both.
def listed (day: Option Date): {Clock, Sql Theatre, Fail, Throw ApiError} List (Text, Int) :=
  let Some day := day else Http.refuse Status.badRequest "no_day" "say which day, as day=2026-12-24"
  let now := Clock.now ()
  let (shows, held) := Sql.transaction (() => ((showsOn day).fetch, (heldAt now).fetch))
  shows.map (show =>
    let taken := (held.find (.key == show.id)).map .total |> .getOr 0
    (show.title, show.seats.toInt - taken))

theorem listedReads ∀ (day: Option Date): Sql.OnlyReadsWithClock (() => listed day) := rule =>
  cases then Sql.StepsWithClock.transactionThen cases (found => cases)

--| A `match` on what was read and a second read only in one of its arms, in a
--| transaction that says what to do when the database is busy; then a refusal
--| that rests on the answer.
def seatsLeft (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} Int :=
  let now := Clock.now ()
  let left := Sql.transaction (busy := Http.busy) (() =>
    match (showById id).first.fetch with
      | None => Http.refuse Status.notFound "no_such_show" "no show has that number"
      | Some show => if show.starts < now then 0 else show.seats.toInt - ((heldAt now).fetch.map .total).sum)
  if left <= 0 then Http.refuse Status.conflict "sold_out" "no seat is left"
  left

theorem seatsLeftReads ∀ (id: Nat): Sql.OnlyReadsWithClock (() => seatsLeft id) := rule =>
  cases then Sql.StepsWithClock.transactionThen cases (found => cases)

--| No transaction: others may change the theatre between the two reads.
def counted (id: Nat): {Sql Theatre, Fail, Throw ApiError} Nat :=
  if !(showById id).any.fetch then Http.refuse Status.notFound "no_such_show" "no show has that number"
  Holds.table.all.fetch.length

theorem countedReads ∀ (id: Nat): Sql.OnlyReads (() => counted id) := rule => cases

--| The same reads in a transaction, which is the last thing done.
def countedOnce (id: Nat): {Clock, Sql Theatre, Fail, Throw ApiError} (Instant, Nat) :=
  let now := Clock.now ()
  if id == 0 then Http.refuse Status.badRequest "no_number" "the shows are numbered from 1"
  Sql.transaction (() => (now, counted id))

theorem countedOnceReads ∀ (id: Nat): Sql.OnlyReadsWithClock (() => countedOnce id) := rule =>
  cases then Sql.StepsWithClock.transaction cases

--| Two transactions, and one proof that `counted` only reads used for both.
def countedTwice (id: Nat): {Sql Theatre, Fail, Throw ApiError} (Nat, Nat) :=
  let first := Sql.transaction (() => counted id)
  let second := Sql.transaction (busy := Http.busy) (() => counted id)
  (first, second)

theorem countedTwiceReads ∀ (id: Nat): Sql.OnlyReads (() => countedTwice id) := rule =>
  let once := countedReads id rule
  cases then Sql.Steps.transactionThen once (first => Sql.Steps.transactionThen once (second => cases))

--| A rule of the theatre, one of its parts about the key.
type Sound (theatre: Theatre): Prop = {
  keyed: Shows.table.Keyed theatre,
  seated: ∀ (show ∈ theatre.shows) => 0 < show.seats
}

theorem listedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (day: Option Date)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => listed day)) :=
  (listedReads day).keeps before

theorem countedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (id: Nat)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcome (() => counted id)) :=
  (countedReads id).keeps before

--| In a service whose other handlers read the clock, this one is asked for at a
--| moment too.
theorem countedKeepsAt ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (id: Nat)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => counted id)) :=
  (countedReads id).withClock.keeps before
