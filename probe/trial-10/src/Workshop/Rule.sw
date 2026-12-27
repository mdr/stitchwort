namespace Workshop.Rule

--| No booking is ever without its deposit, whatever is asked and whatever the payment API answers.
import Std (Bool, Clock, Empty, Fail, Http, Instant, List, Nat, Option, Result, SafeNat, Sql, Text, Throw, Void)
import Std.Http (Client, Problem, Request, Response)
import Workshop (Payments, Service, Work)
import Workshop.Service (NewBooking)
import Workshop.Tables (Booking, Bookings, Deposit, Deposits, Shop, Taking)
import Workshop.Work (Apis, News, Taking.hearing)
import Workshop.Tables (Events, Standing)

--| Every booking has its deposit.
def Shop.Owing (shop: Shop): Prop := ∀ (b ∈ shop.bookings) => ∃ (d ∈ shop.deposits) => d.booking = b.id

--| Booking keeps the rule: the two writes together give the new booking its deposit.
theorem bookKeeps ∀ (shop middle after: Shop) (new: NewBooking) (id: Nat)
    (before: shop.Owing) (added: (Service.bookingAdd new).Allows shop (Ok (id, middle)))
    (done: (Service.depositInsert id new).apply middle = Ok after):
    after.Owing :=
  rewrite (Service.depositInsert id new).savedIs middle after done,
      (Service.bookingAdd new).savedIs shop id middle added then
    (b member =>
      match member with
        | Inl isNew => (_, Inl byComputing, rewrite <- isNew)
        | Inr old =>
          match before b old with
            | (d, there, its) => (d, Inr there, its))

theorem bookedKeeps ∀ (shop: Shop) (way: Sql.Way) (new: NewBooking) (before: shop.Owing):
    Sql.keeps Shop.Owing shop way (Sql.outcome (() => Service.booked new)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (Service.bookingAs new.reference).first.means way shop with
      | Some _ => before
      | None =>
        match ran: (Service.bookingAdd new).onModel way.asked shop with
          | Err _ => before
          | Ok (id, middle) =>
            match saved: (Service.depositInsert id new).apply middle with
              | Err _ => before
              | Ok after =>
                bookKeeps shop middle after new id before (Sql.Add.onModelSaved _ way.asked shop middle id ran) saved

theorem emptyOwing: Shop.empty.Owing := (b none => Void.impossible none)

--| A write to deposits that leaves each for the booking it was for keeps the rule.
theorem mapKeeps ∀ (shop after: Shop) (f: Deposit → Deposit) (before: shop.Owing)
    (same: ∀ (d: Deposit) => (f d).booking = d.booking)
    (bookings: after.bookings = shop.bookings)
    (deposits: after.deposits = shop.deposits.map f):
    after.Owing :=
  b member =>
    match before b (rewrite <- bookings then member) with
      | (d, there, its) => (f d, rewrite deposits then List.memMap _ d there f, rewrite same d then its)

theorem setKeeps ∀ (shop after: Shop) (booking: Nat) (state: Taking) (before: shop.Owing)
    (done: (Deposits.table.set [Sql.to .state state] .booking (Sql.is booking)).apply shop = Ok after):
    after.Owing :=
  let f := (d: Deposit) =>
    if ((Sql.is booking).on (.booking)).holds d then Sql.Change.all [Sql.to .state state] d else d
  let same: ∀ (d: Deposit) => (f d).booking = d.booking := d =>
    match ((Sql.is booking).on (.booking)).holds d with
      | True => byComputing
      | False => byComputing
  rewrite (Deposits.table.set [Sql.to .state state] .booking (Sql.is booking)).savedIs shop after done then
    mapKeeps shop _ f before same byComputing byComputing

theorem changeKeeps ∀ (shop after: Shop) (deposit: Deposit) (before: shop.Owing)
    (done: (Deposits.table.change deposit).apply shop = Ok after):
    after.Owing :=
  let f := (d: Deposit) => if Deposits.table.key.clash d deposit then deposit else d
  let same: ∀ (d: Deposit) => (f d).booking = d.booking := d =>
    match hit: Deposits.table.key.clash d deposit with
      | True => arithmetic
      | False => byComputing
  rewrite (Deposits.table.change deposit).savedIs shop after done then
    mapKeeps shop _ f before same byComputing byComputing

theorem noticeKeeps ∀ (shop after: Shop) (booking id: Nat) (body: Text) (due: Instant)
    (before: shop.Owing) (done: (Work.notice booking body due).Allows shop (Ok (id, after))):
    after.Owing :=
  rewrite (Work.notice booking body due).savedIs shop id after done then before

theorem noteKeeps ∀ (shop after: Shop) (booking: Nat) (payment: Text) (before: shop.Owing)
    (done: (Work.noteNumber booking payment).apply shop = Ok after):
    after.Owing :=
  let chosen := ((Sql.is booking).on (.booking)).and ((Sql.is Taking.Asked).on (.state))
  let f := (d: Deposit) => if chosen.holds d then Sql.Change.all [Sql.to .payment (Some payment)] d else d
  let same: ∀ (d: Deposit) => (f d).booking = d.booking := d =>
    match chosen.holds d with
      | True => byComputing
      | False => byComputing
  rewrite (Work.noteNumber booking payment).savedIs shop after done then
    mapKeeps shop _ f before same byComputing byComputing

--| Marking a deposit as asked for keeps the rule.
theorem claimSteps ∀ (booking: Nat): Sql.Steps Shop.Owing (() => Work.claim booking) :=
  Sql.Steps.transaction (now way before =>
    match (Work.depositOf booking).first.means way now with
      | None => byComputing
      | Some deposit =>
        match deposit.state == Taking.Owed with
          | True => now before =>
            match saved: (Deposits.table.set [Sql.to .state Taking.Asked] .booking (Sql.is booking)).apply now with
              | Ok after => (setKeeps now after booking Taking.Asked before saved, byComputing)
              | Err _ => _ => byComputing
          | False =>
            match deposit.state == Taking.Asked with
              | True => byComputing
              | False => byComputing)

theorem settleSteps ∀ (at: Instant) (booking: Nat) (payment: Option Text) (news: News):
    Sql.Steps Shop.Owing (() => Work.settle at booking payment news) :=
  Sql.Steps.transaction (now way before =>
    match (Work.depositOf booking).first.means way now with
      | None => byComputing
      | Some deposit =>
        match deposit.state.hearing news != deposit.state with
          | False => byComputing
          | True =>
            let changed: Deposit := { deposit | state = deposit.state.hearing news, payment }
            now before =>
              match saved: (Deposits.table.change changed).apply now with
                | Ok middle => (
                  changeKeeps now middle changed before saved,
                  now way before =>
                    match ran: (Work.notice booking news.words at).onModel way now with
                      | Ok (id, after) => (
                        noticeKeeps now after booking id news.words at before
                          (Sql.Add.onModelSaved _ way now after id ran),
                        byComputing
                      )
                      | Err _ => _ => byComputing
                )
                | Err _ => stopped => Empty.impossible stopped)

theorem recordSteps ∀ (at: Instant) (booking: Nat) (answer: Result Payments.Payment Problem):
    Sql.Steps Shop.Owing (() => Work.record at booking answer) :=
  match answer with
    | Ok payment =>
      match News.of payment with
        | Some news => Sql.Steps.bind (settleSteps at booking (Some payment.id) news) (_ => byComputing)
        | None => now before =>
          match saved: (Work.noteNumber booking payment.id).apply now with
            | Ok after => (noteKeeps now after booking payment.id before saved, byComputing)
            | Err _ => _ => byComputing
    | Err problem =>
      match problem.refusedWith (Http.Status.of 402) Payments.Refusal with
        | Ok refusal => Sql.Steps.bind (settleSteps at booking None DidNot) (_ => byComputing)
        | Err problem => byComputing

--| Cancelling marks a booking and moves its deposit: each is still for the other.
theorem cancelKeeps ∀ (shop after: Shop) (deposit: Deposit) (state: Taking) (before: shop.Owing)
    (done: (Service.cancelWrite deposit state).apply shop = Ok after):
    after.Owing :=
  let (middle, first, second) := Sql.Write.thenSaved _ _ shop after done
  let marked: middle.Owing :=
    rewrite (Bookings.table.set [Sql.to .state Standing.Cancelled] .id (Sql.is deposit.booking)).savedIs shop middle
            first then
      (b member =>
        match List.memMapIf _ _ _ b member with
          | (old, there, Inl (_, same)) => rewrite same then before old there
          | (old, there, Inr (_, same)) => rewrite same then before old there)
  changeKeeps middle after { deposit | state } marked second

--| Whatever event comes, however often, the rule is kept.
theorem heardSteps ∀ (at: Instant) (id: Text) (about: Option Payments.Payment):
    Sql.Steps Shop.Owing (() => Service.heard at id about) :=
  Sql.Steps.transaction (now before =>
    match saved: (Events.table.insert { id, received = at }).apply now with
      | Err clash =>
        match clash with
          | Sql.Clash.Taken _ => byComputing
          | _ => _ => byComputing
      | Ok after => (
        rewrite (Events.table.insert { id, received = at }).savedIs now after saved then before,
        match about with
          | None => byComputing
          | Some payment =>
            match Service.learnt payment with
              | None => byComputing
              | Some (booking, news) =>
                Sql.Steps.bind (settleSteps at booking (Some payment.id) news) (_ => byComputing)
      ))
