namespace Gym.Mollie
-- The payment provider, Mollie, as far as the gym uses it. The pages, read on 27 December 2026:
--   https://docs.mollie.com/reference/create-payment
--   https://docs.mollie.com/reference/get-payment
--   https://docs.mollie.com/reference/create-refund
--   https://docs.mollie.com/reference/api-idempotency
--   https://docs.mollie.com/reference/webhooks
--   https://docs.mollie.com/docs/handling-payment-status
--   https://docs.mollie.com/reference/handling-errors
--   https://docs.mollie.com/reference/rate-limiting
import Std (Duration, Json, Nat, Option, Rat, Result, Spelling, Sql, Text)
import Std.Json (JText)
import Std.Http (Client, Hole, Origin, Path, Problem)
import Std.Http.Method (Get, Post)

--| What Mollie says of a payment. A word that its page doesn't list is kept as `Other`.
@[json, json.names "snake_case"]
type Word =
  | Open
  | Pending
  | Authorized
  | Paid
  | Canceled
  | Expired
  | Failed
  | @[json.other] Other (word: Text)

def Word.spelling: Spelling.Open Word := Json.openSpelling Other cases

instance Word.stored: Sql.Stored Word := Word.spelling.stored
instance Word.plain: Sql.Plain Word := Word.spelling.plain

--| An amount in euros, which Mollie writes as text with two decimals: `"10.00"`.
type Euros = { cents: Nat }

instance Euros.json: Json.Codec Euros := Json.Codec.via (euros => (euros.cents.toRat / 100).toDecimalText 2) (text =>
  match (Rat.ofText text).map (euros => euros * 100) with
    | Some cents if cents.isInteger ∧ 0 ≤ cents => Ok { cents = cents.num.natAbs }
    | _ => Err "expected an amount such as \"10.00\"")

@[json]
type Amount = { currency: Text, value: Euros }

def Amount.euros (cents: Nat): Amount := { currency = "EUR", value = { cents } }

@[json]
type NewPayment = {
  amount: Amount,
  description: Text,
  redirectUrl: Text,
  webhookUrl: Text,
  metadata: Text
}

@[json]
type Link = { href: Text }

--| `checkout` is where the member pays. A payment that is paid for has none.
@[json]
type Links = { checkout: Option Link }

--| `metadata` is what we gave with the payment. Another program on the same account may give any JSON there.
@[json]
type Payment = {
  id: Text,
  status: Word,
  metadata: Option Json,
  @[json.name "_links"] links: Links
}

@[json]
type NewRefund = { amount: Amount, description: Text }

@[json]
type Refund = { id: Text, status: Text }

--| What we call a booking at Mollie, in the metadata and in the idempotency key.
def reference (booking: Nat): Text := "gym-booking-${booking}"

--| The booking that a payment is for, if it is one of ours.
def Payment.booking (payment: Payment): Option Nat := match payment.metadata with
  | Some (JText ("gym-booking-" ++ number)) => number.toNat
  | _ => None

--| Where Mollie is, and what it is told of us: where the member goes after paying, and where the hook is.
type Shop = { api: Origin, back: Text, hook: Text }

--| Asks for the payment for a booking. However often it is asked within the hour that Mollie remembers the key,
--| it is one payment.
def Shop.ask (shop: Shop) (booking cents: Nat): {Client} Result Payment Problem :=
  Client.call Post shop.api
    (Path.from "payments" |> .body NewPayment)
    {
      amount = Amount.euros cents,
      description = "Climbing class, booking ${booking}",
      redirectUrl = shop.back,
      webhookUrl = shop.hook,
      metadata = reference booking
    }
    Payment
    (within := Duration.ofSeconds 4)
    (headers := [("idempotency-key", reference booking)])

def Shop.payment (shop: Shop) (id: Text): {Client} Result Payment Problem :=
  Client.call Get shop.api (Path.from "payments" |> .hole (Hole.text "id")) id Payment (within := Duration.ofSeconds 4)

--| Gives all the money of a payment back.
def Shop.refund (shop: Shop) (payment: Text) (booking cents: Nat): {Client} Result Refund Problem :=
  Client.call Post shop.api
    (Path.from "payments" |> .hole (Hole.text "id") |> .at "refunds" |> .body NewRefund)
    (payment, { amount = Amount.euros cents, description = "Climbing class, booking ${booking}" })
    Refund
    (within := Duration.ofSeconds 4)
    (headers := [("idempotency-key", "refund-${reference booking}")])
