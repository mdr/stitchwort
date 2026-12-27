namespace Workshop.Work

--| What is owed to the two APIs, and doing it. Each piece of work is a row that
--| was saved before anybody is called, so a program that stops half-way leaves
--| the row, and the next one to look asks again with the same key.
import Std (Bool, Clock, Duration, Fail, Http, Instant, List, Map, Nat, Option, Result, SafeNat, Sql, Text, Throw)
import Std.Http (ApiError, Client, Origin, Problem)
import Std.Http.Problem (Refused)
import Workshop (Messages, Payments)
import Workshop.Payments (Payment, Status)
import Workshop.Tables (
  Booking,
  Bookings,
  Deposit,
  Deposits,
  Notice,
  Notices,
  Shop,
  Taking,
  Asked,
  Owed,
  Paid,
  RefundOwed,
  Refunded,
  Void
)

--| Where the two APIs are.
type Apis = { payments: Origin, messages: Origin }

--| What we can learn about a payment.
type News = | WentThrough | DidNot

def News.of (payment: Payment): Option News := match payment.status with
  | Status.Succeeded => Some WentThrough
  | Status.Failed => Some DidNot
  | Status.Processing => None
  | Status.Other _ => None

--| Where a deposit stands after the news. Only one that is waiting for news moves.
def Taking.hearing: Taking → News → Taking
  | Asked, WentThrough => Paid
  | Asked, DidNot => Taking.Failed
  | Owed, WentThrough => Paid
  | Owed, DidNot => Taking.Failed
  | taking, _ => taking

--| What was saved, or a failure that says why the database refused it: a clash here is a mistake of ours.
def kept: Result a Sql.Clash → {Fail} a
  | Ok saved => saved
  | Err clash => Fail.fail "the database refused a write: ${clash}"

def depositOf (booking: Nat): Sql.Query Shop Deposit := Deposits.table.all |> .whereIs .booking booking

def notice (booking: Nat) (body: Text) (due: Instant): Sql.Add Shop :=
  Notices.table.add (id => { id, booking, body, due, sent = False })

def News.words: News → Text
  | WentThrough => "Your deposit has arrived. See you at the workshop."
  | DidNot => "Your deposit could not be taken. Please get in touch."

--| Writes down what is known of a deposit, and a notice to the customer the first time it is settled.
def settle (now: Instant) (booking: Nat) (payment: Option Text) (news: News): {Sql Shop, Fail, Throw ApiError} () :=
  Sql.transaction (busy := Http.busy) (() =>
    match (depositOf booking).first.fetch with
      | None => ()
      | Some deposit =>
        let state := deposit.state.hearing news
        if state != deposit.state then
          kept (Deposits.table.change { deposit | state, payment }).save
          let _ := kept (notice booking news.words now).save
          ()
        else ())

--| Marks a deposit as asked for, just before the call, unless it has moved since. What is to be asked, if anything.
def claim (booking: Nat): {Sql Shop, Fail, Throw ApiError} Option Deposit := Sql.transaction (busy := Http.busy) (() =>
  match (depositOf booking).first.fetch with
    | Some deposit if deposit.state == Owed =>
      kept (Deposits.table.set [Sql.to .state Asked] .booking (Sql.is booking)).save
      Some { deposit | state = Asked }
    | Some deposit if deposit.state == Asked => Some deposit
    | _ => None)

--| Asks the payment API for a deposit. Asking again with the same key gives
--| the first answer again, so a payment that was still under way is looked up instead.
def ask (apis: Apis) (deposit: Deposit) (amount: SafeNat): {Client} Result Payment Problem := match deposit.payment with
  | Some payment => Payments.lookUp apis.payments payment
  | None => Payments.ask apis.payments (Payments.depositKey deposit.booking) {
    amount,
    currency = "gbp",
    source = deposit.source,
    metadata = [("booking", "${deposit.booking}")].toMap
  }

--| Notes the payment's number, if the deposit still waits for news of it.
def noteNumber (booking: Nat) (payment: Text): Sql.Write Shop :=
  Deposits.table.setThat
    [Sql.to .payment (Some payment)]
    (((Sql.is booking).on .booking).and ((Sql.is Asked).on .state))

--| Writes down what the payment API answered. `Some` is a line for the log.
def record (now: Instant) (booking: Nat) (answer: Result Payment Problem):
    {Sql Shop, Fail, Throw ApiError} Option Text :=
  match answer with
    | Ok payment =>
      match News.of payment with
        | Some news =>
          settle now booking (Some payment.id) news
          None
        | None =>
          kept (noteNumber booking payment.id).save
          Some "deposit ${booking}: ${payment.id} is ${payment.status}"
    | Err problem =>
      match problem.refusedWith (Http.Status.of 402) Payments.Refusal with
        | Ok refusal =>
          settle now booking None DidNot
          Some "deposit ${booking}: ${refusal.error.kind}, ${refusal.error.code.getOr "no code"}"
        | Err problem => Some "deposit ${booking}: ${problem.describe}"

--| Asks for a booking's deposit, if there is one to ask for, and writes down the answer.
def collect (apis: Apis) (booking: Nat): {Client, Clock, Sql Shop, Fail, Throw ApiError} Option Text :=
  let Some deposit := claim booking else None
  let Some amount := SafeNat.ofNat deposit.pence else Some "deposit ${booking}: too big to ask for"
  let answer := ask apis deposit amount
  record (Clock.now ()) booking answer

--| Gives a deposit back, once.
def giveBack (apis: Apis) (deposit: Deposit): {Client, Sql Shop, Fail} Option Text :=
  let Some payment := deposit.payment else Some "refund ${deposit.booking}: no payment is known"
  let Some amount := SafeNat.ofNat deposit.pence else Some "refund ${deposit.booking}: too big"
  match Payments.refund apis.payments (Payments.refundKey deposit.booking) { payment, amount } with
    | Ok _ =>
      kept (Deposits.table.set [Sql.to .state Refunded] .booking (Sql.is deposit.booking)).save
      None
    | Err problem => Some "refund ${deposit.booking}: ${problem.describe}"

--| Tells a customer something. A 429 or an outage puts the notice off.
def tell (apis: Apis) (notice: Notice): {Client, Clock, Sql Shop, Fail} Option Text :=
  let Some booking := (Bookings.table.all |> .whereIs .id notice.booking).first.fetch else None
  let new := { clientReference = "notice-${notice.id}", toName = booking.customer, bodyText = notice.body }
  match Messages.send apis.messages new with
    | Ok _ =>
      kept (Notices.table.set [Sql.to .sent True] .id (Sql.is notice.id)).save
      None
    | Err problem =>
      let due := (Clock.now ()).plus (Messages.waitFor problem)
      kept (Notices.table.set [Sql.to .due due] .id (Sql.is notice.id)).save
      Some "notice ${notice.id}: ${problem.describe}"

def waiting: Sql.Ordered Shop Deposit Deposit :=
  Deposits.table.all |> .where .state (Sql.isIn [Owed, Asked]) |> .orderBy .booking |> .limit 20

def toGiveBack: Sql.Ordered Shop Deposit Deposit :=
  Deposits.table.all |> .whereIs .state RefundOwed |> .orderBy .booking |> .limit 20

def toTell (now: Instant): Sql.Ordered Shop Notice Notice :=
  Notices.table.all |> .whereIs .sent False |> .where .due (Sql.atMost now) |> .orderBy .id |> .limit 20

--| Does what there is to do now, and says what went wrong.
def round (apis: Apis): {Client, Clock, Sql Shop, Fail, Throw ApiError} List Text :=
  let asked := waiting.fetch.filterMap (deposit => collect apis deposit.booking)
  let returned := toGiveBack.fetch.filterMap (giveBack apis)
  let told := (toTell (Clock.now ())).fetch.filterMap (tell apis)
  asked ++ returned ++ told
