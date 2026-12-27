namespace Gym.Worker
-- The program beside the service: it asks Mollie how the held places stand, gives money back, and lets go of
-- places that nobody paid for. `round` returns its lines for the log, so that it can be proved about.
import Std (Clock, Duration, Fail, List, Nat, Option, Result, Sql, Text)
import Std.Http (Client, Problem)
import Gym.Api (Standing)
import Gym.Data (..)
import Gym.Mollie (Payment, Refund, Shop)

--| How long a place is held for somebody who hasn't paid.
def patience: Duration := Duration.ofMinutes 15

--| Saves a write. A refusal is a line for the log: what Mollie sends may be more than the database can hold, and
--| the other bookings go on.
def written (booking: Nat) (write: Sql.Write Gym): {Sql Gym, Fail} Option Text := match write.save with
  | Ok _ => None
  | Err clash => Some "booking ${booking}: not saved: ${clash}"

def learned (booking: Booking) (answer: Result Payment Problem): {Sql Gym, Fail} Option Text := match answer with
  | Err problem => Some "booking ${booking.id}: ${problem.describe}"
  | Ok payment =>
    let checkout := payment.links.checkout.map .href
    let address := checkout.flatMap (address => written booking.id (payAt booking.member booking.id payment.id address))
    match address with
      | Some line => Some line
      | None => written booking.id (settled booking.id payment.id payment.status)

@[allow "unused-ability"] -- the clock is there for the law of a worker's steps, which needs this row
--| Asks how a held place's payment stands: the hook may have been lost, or the answer that had the payment in it.
def chased (shop: Shop) (booking: Booking): {Client, Clock, Sql Gym, Fail} Option Text := match booking.payment with
  | Some payment => learned booking (shop.payment payment)
  | None => learned booking (shop.ask booking.id booking.cents)

def refunded (booking: Booking) (answer: Result Refund Problem): {Sql Gym, Fail} Option Text := match answer with
  | Err problem => Some "booking ${booking.id}: no refund yet: ${problem.describe}"
  | Ok _ => written booking.id (moved booking.id Refunding Refunded)

@[allow "unused-ability"] -- as for `chased`
--| Asks for the money of one booking back.
def repaid (shop: Shop) (booking: Booking): {Client, Clock, Sql Gym, Fail} Option Text := match booking.payment with
  | None => Some "booking ${booking.id}: a refund is due, but it has no payment: look at Mollie"
  | Some payment => refunded booking (shop.refund payment booking.id booking.cents)

--| One round: every held place, every refund that is due, and then the places held for too long.
def round (shop: Shop): {Client, Clock, Sql Gym, Fail} List Text :=
  let asked := (standingSo Held).fetch.filterMap (chased shop)
  let paidBack := (standingSo Refunding).fetch.filterMap (repaid shop)
  let gone := written 0 (letGo ((Clock.now ()).minus patience))
  [..asked, ..paidBack, ..gone.toList]
