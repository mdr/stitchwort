-- What the parcel service of ../microservices/layered.sw grows next, as an
-- ordinary service does: a tariff in bands, a parcel's status, an invoice
-- with a voucher, payment by instalments, and a booking that is safe to
-- retry. Each part is followed by what its owner wants to be true of it.
namespace Parcels.Next

import Std (List, Nat, Option, Text)

-- The tariff

--| The price in pence of carrying a parcel of this weight.
def priceFor (grams: Nat): Nat :=
  if grams ≤ 1000 then 350
  else if grams ≤ 5000 then 600
  else if grams ≤ 20000 then 1100
  else 1900

--| A heavier parcel never costs less.
theorem heavierNeverCheaper ∀ (lighter heavier: Nat) (order: lighter ≤ heavier): priceFor lighter ≤ priceFor heavier :=
  cases

-- A parcel's status

type Status = | Booked | Collected | Delivered | Cancelled

type Event = | Collect | Deliver | Cancel

--| How far along a parcel is: an event only ever moves it up.
def Status.rank: Status → Nat
  | Booked => 0
  | Collected => 1
  | Delivered => 2
  | Cancelled => 2

--| The status after an event, or `None` where the event makes no sense.
def Status.after (status: Status) (event: Event): Option Status := match (status, event) with
  | (Booked, Collect) => Some Collected
  | (Booked, Cancel) => Some Cancelled
  | (Collected, Deliver) => Some Delivered
  | _ => None

--| A status never goes backwards, and never stays where it is.
theorem Status.neverBackwards ∀ (status next: Status) (event: Event)
    (moved: status.after event = Some next):
    status.rank < next.rank :=
  cases

--| Nothing happens to a delivered or a cancelled parcel.
theorem Status.finished ∀ (status: Status) (event: Event) (done: status.rank = 2): status.after event = None := cases

-- An invoice

type Line = { item: Text, pence: Nat }

def Line.total (lines: List Line): Nat := lines.sumBy .pence

type Invoice = { lines: List Line, discount: Nat, toPay: Nat }

--| The invoice for these lines, with a voucher worth up to `voucher` pence.
def Invoice.make (lines: List Line) (voucher: Nat): Invoice :=
  let discount := Nat.min voucher (Line.total lines)
  { lines, discount, toPay = Line.total lines - discount }

--| What is paid and what is discounted make the lines' total, whatever the
--| voucher: a voucher larger than the order isn't recorded as a discount
--| nobody received.
theorem Invoice.addsUp ∀ (lines: List Line) (voucher: Nat):
    (Invoice.make lines voucher).toPay + (Invoice.make lines voucher).discount = Line.total lines :=
  arithmetic

-- Instalments

--| A sum in pence as `parts` payments: equal shares, the last one taking the
--| odd pennies.
def instalments (pence parts: Nat): List Nat := match parts with
  | 0 => [pence]
  | Succ more => List.replicate more (pence / parts) ++ [pence - more * (pence / parts)]

theorem sumReplicate ∀ (count value: Nat): (List.replicate count value).sum = count * value := match count with
  | 0 => byComputing
  | Succ less => rewrite List.sumCons value (List.replicate less value), sumReplicate less value then algebra

theorem shareFits ∀ (pence more: Nat): more * (pence / Succ more) ≤ pence := calc more * (pence / Succ more)
  _ ≤ Succ more * (pence / Succ more) := Nat.leMulRight more (Succ more) (pence / Succ more) arithmetic
  _ = pence / Succ more * Succ more := algebra
  _ ≤ pence := Nat.divMulLe pence (Succ more)

--| The instalments come to the sum, to the penny, however it divides.
theorem instalmentsAddUp ∀ (pence parts: Nat): (instalments pence parts).sum = pence := match parts with
  | 0 => byComputing
  | Succ more =>
    rewrite List.sumAppend (List.replicate more (pence / Succ more)) [pence - more * (pence / Succ more)],
        sumReplicate more (pence / Succ more) then
      arithmetic [shareFits pence more]

-- Booking, safe to retry

type ParcelId = new Nat

type Parcel = { postcode: Text, grams: Nat, pence: Nat }

--| The parcels, and for each request key already answered, the parcel it made.
type Store = { parcels: List Parcel, answered: List (Text, ParcelId) }

--| Books a parcel under the client's request key. A key seen before is
--| answered with the parcel it made the first time.
def Store.book (store: Store) (key: Text) (parcel: Parcel): (Store, ParcelId) := match store.answered.lookup key with
  | Some id => (store, id)
  | None =>
    let id := ParcelId store.parcels.length
    ({ parcels = store.parcels ++ [parcel], answered = [(key, id), ..store.answered] }, id)

--| Sending a booking again changes nothing and gets the same answer: a
--| client that retries after a timeout doesn't book, or pay for, two parcels.
theorem Store.retryChangesNothing ∀ (store: Store) (key: Text) (parcel: Parcel):
    (store.book key parcel).fst.book key parcel = store.book key parcel :=
  match answered: store.answered.lookup key with
    | Some id => rewrite answered
    | None => rewrite List.lookup.eq2 key (ParcelId store.parcels.length) store.answered key byComputing

test "instalments of £1 in three" := instalments (pence := 100) (parts := 3) == [33, 33, 34]

test "a retry" :=
  let parcel: Parcel := { postcode = "EH1 1AA", grams = 1200, pence = 600 }
  let (once, id) := Store.book { parcels = [], answered = [] } "k1" parcel
  (once.book "k1" parcel).snd == id ∧ (once.book "k1" parcel).fst.parcels.length == 1
