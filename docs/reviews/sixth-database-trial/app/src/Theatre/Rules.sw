-- The rules of the box office, and that every request keeps them.
namespace Theatre.Rules

import Std (Bool, Clock, DecEq, Eq, Fail, Http, Instant, Json, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Http (ApiError, Request, Response)
import Std.Sql.Clash (Taken)
import Std.Sql.Pieces (Last, Then)
import Theatre.Service (
  OrderAsked,
  ShowAsked,
  freeListed,
  orderPosted,
  showPosted,
  Order,
  Orders,
  Place,
  Seat,
  Seats,
  Show,
  Shows,
  Theatre,
  Ticket,
  Tickets,
  cancel,
  cancelled,
  chosen,
  newOrder,
  newSeat,
  newShow,
  newTicket,
  opened,
  orderById,
  ordered,
  respond,
  seatsOf,
  showById
)

-- The rule

--| The ticket's order is there, and its seat is a seat of that order's show.
def Placed (seats: List Seat) (orders: List Order) (ticket: Ticket): Prop :=
  ∃ (order ∈ orders) => order.id = ticket.order ∧ (∃ (seat ∈ seats) => seat.id = ticket.seat ∧ seat.show = order.show)

--| The order's show is there, and allows as many tickets as the order has.
def Within (shows: List Show) (tickets: List Ticket) (order: Order): Prop :=
  ∃ (show ∈ shows) => show.id = order.show ∧ (tickets.filter (.order == order.id)).length ≤ show.most

type Sound (theatre: Theatre): Prop = {
  placed: ∀ (ticket ∈ theatre.tickets) => Placed theatre.seats theatre.orders ticket,
  within: ∀ (order ∈ theatre.orders) => Within theatre.shows theatre.tickets order,
  shows: Shows.table.Keyed theatre,
  orders: Orders.table.Keyed theatre
}

theorem emptySound: Sound ({ shows = [], seats = [], orders = [], tickets = [] }: Theatre) := {
  placed = (ticket none => Void.impossible none),
  within = (order none => Void.impossible none),
  shows = byComputing,
  orders = byComputing
}

-- Tickets of an order, as adding them changes them

def ticketFor (order: Nat) (seat: Seat) (id: Nat): Ticket := { id, order, seat = seat.id }

--| New tickets of an order are counted with those it had.
theorem countNew ∀ (order: Nat) (seats: List Seat) (keys: List Nat) (tickets: List Ticket)
    (many: keys.length = seats.length):
    (((seats.zipWith keys (ticketFor order)).reverseOnto tickets).filter (.order == order)).length
      = seats.length + (tickets.filter (.order == order)).length :=
  match seats, keys with
    | [], _ => byComputing
    | [seat, ..rest], [id, ..later] =>
      rewrite countNew order rest later [ticketFor order seat id, ..tickets] (Nat.succInjective many),
          DecEq.refl order then
        arithmetic

--| Another order has the tickets it had.
theorem countOther ∀ (order other: Nat)
    (differs: (order == other) = False)
    (seats: List Seat) (keys: List Nat) (tickets: List Ticket):
    ((seats.zipWith keys (ticketFor order)).reverseOnto tickets).filter (.order == other)
      = tickets.filter (.order == other) :=
  match seats, keys with
    | [], _ => byComputing
    | [seat, ..rest], [] => byComputing
    | [seat, ..rest], [id, ..later] =>
      rewrite countOther order other differs rest later [ticketFor order seat id, ..tickets], differs

--| Each seat has its ticket among the new ones.
theorem ticketThere ∀ (order: Nat) (seats: List Seat) (keys: List Nat) (tickets: List Ticket)
    (many: keys.length = seats.length) (seat: Seat)
    (asked: seat ∈ seats):
    ∃ (ticket ∈ (seats.zipWith keys (ticketFor order)).reverseOnto tickets) => ticket.order = order
      ∧ ticket.seat = seat.id :=
  match seats, keys with
    | [first, ..rest], [id, ..later] =>
      match asked with
        | Inl isFirst => (
          ticketFor order first id,
          (List.memReverseOnto _ (rest.zipWith later (ticketFor order)) _).backward (Inr (Inl byComputing)),
          byComputing,
          rewrite isFirst
        )
        | Inr others =>
          ticketThere order rest later [ticketFor order first id, ..tickets] (Nat.succInjective many) seat others

--| An order that has just been given its number has no tickets.
theorem noneYet ∀ (theatre middle: Theatre) (show: Nat) (customer: Text) (now: Instant) (order: Nat)
    (before: Sound theatre) (saved: (newOrder show customer now).Allows theatre (Ok (order, middle))):
    theatre.tickets.filter (.order == order) = [] :=
  List.filterNone _ _ (ticket member =>
    match same: ticket.order == order with
      | False => byComputing
      | True =>
        let (its, there, isIts, _) := before.placed ticket member
        let isNew :=
          (Orders.table.makes .id).insertNew
            (id => { id, show, customer, made = now })
            theatre
            middle
            order
            saved
            its
            there
        Void.impossible (isNew (Eq.trans isIts (DecEq.sound same))))

-- What the pure part of an order finds

--| The seats chosen are the show's, one for each place, in order.
type Found (seats: List Seat) (asked: List Place) (found: List Seat): Prop = {
  many: found.length = asked.length,
  there: ∀ (seat ∈ found) => seat ∈ seats,
  each: ∀ (place ∈ asked) => ∃ (seat ∈ found) => seat.isAt place = True
}

theorem chosenFinds ∀ (seats: List Seat) (asked: List Place) (found: List Seat)
    (done: chosen seats asked = Some found):
    Found seats asked found :=
  match asked with
    | [] =>
      rewrite <- Option.someInjective done then
        { many = byComputing, there = (seat none => Void.impossible none), each = (place none => Void.impossible none) }
    | [place, ..rest] =>
      match first: seats.find (.isAt place) with
        | Some seat =>
          match others: chosen seats rest with
            | Some more =>
              let (isIt, member) := List.findSome seats _ seat first
              let later := chosenFinds seats rest more others
              rewrite <- Option.someInjective done then
                {
                  many = arithmetic [later.many],
                  there = (one there =>
                    match there with
                      | Inl isFirst => rewrite <- isFirst then member
                      | Inr old => later.there one old),
                  each = (one there =>
                    match there with
                      | Inl isFirst => (seat, Inl byComputing, rewrite <- isFirst then isIt)
                      | Inr old =>
                        let (its, itsThere, isAt) := later.each one old
                        (its, Inr itsThere, isAt))
                }

-- Each write

theorem Placed.more ∀ (seats later: List Seat) (orders: List Order) (ticket: Ticket)
    (kept: ∀ (seat ∈ seats) => seat ∈ later)
    (placed: Placed seats orders ticket):
    Placed later orders ticket :=
  let (order, there, isIts, seat, seatThere, isSeat, sameShow) := placed
  (order, there, isIts, seat, kept seat seatThere, isSeat, sameShow)

theorem openedSound ∀ (theatre middle after: Theatre) (title: Text) (starts: Instant) (most show: Nat)
    (places: List Place) (keys: List Nat)
    (before: Sound theatre) (saved: (newShow title starts most).Allows theatre (Ok (show, middle)))
    (allowed: Sql.Add.AllowsAll (places.map (newSeat show)) middle (Ok (keys, after))):
    Sound after :=
  let added :=
    Seats.table.addEachSaved
      (Sql.column .id)
      (place id => { id, show, row = place.row, number = place.number })
      byComputing
      (seat id => byComputing)
      (state old new => byComputing)
      (state => byComputing)
      places
      middle
      after
      keys
      allowed
  let keyed: Shows.table.Keyed middle := Sql.Table.addKeyed saved
  rewrite (newShow title starts most).savedIs theatre show middle saved at keyed then
    rewrite added.left, (newShow title starts most).savedIs theatre show middle saved then
      {
        placed = ticket member =>
          Placed.more theatre.seats _ theatre.orders ticket
            (seat there => (List.memReverseOnto seat _ theatre.seats).backward (Inr there))
            (before.placed ticket member),
        within = order member =>
          let (its, there, rest) := before.within order member
          (its, Inr there, rest),
        shows = keyed,
        orders = before.orders
      }

--| What it says that an order's tickets were all saved.
theorem addedTickets ∀ (middle after: Theatre) (order: Nat) (found: List Seat) (keys: List Nat)
    (allowed: Sql.Add.AllowsAll (found.map (newTicket order)) middle (Ok (keys, after))):
    Sql.Table.AddedEach Theatre Ticket Seat Tickets.table (Sql.column .id) (ticketFor order) found middle after keys :=
  Tickets.table.addEachSaved
    (Sql.column .id)
    (ticketFor order)
    byComputing
    (ticket id => byComputing)
    (state old new => byComputing)
    (state => byComputing)
    found
    middle
    after
    keys
    allowed

theorem orderedSound ∀ (theatre middle after: Theatre) (show: Show) (number: Nat) (customer: Text) (now: Instant)
    (order: Nat) (asked: List Place) (found: List Seat) (keys: List Nat)
    (before: Sound theatre)
    (there: show ∈ theatre.shows)
    (isIt: show.id = number)
    (few: asked.length ≤ show.most)
    (its: ∀ (seat ∈ found) => seat ∈ theatre.seats ∧ seat.show = number)
    (many: found.length = asked.length) (saved: (newOrder number customer now).Allows theatre (Ok (order, middle)))
    (allowed: Sql.Add.AllowsAll (found.map (newTicket order)) middle (Ok (keys, after))):
    Sound after :=
  let added := addedTickets middle after order found keys allowed
  let none := noneYet theatre middle number customer now order before saved
  let keyed: Orders.table.Keyed middle := Sql.Table.addKeyed saved
  let is := (newOrder number customer now).savedIs theatre order middle saved
  rewrite is at keyed then
    rewrite added.left, is then
      {
        placed = Sql.Table.addedEvery
          (Placed theatre.seats _)
          (ticketFor order)
          found
          keys
          theatre.tickets
          (ticket member =>
            let (old, oldThere, rest) := before.placed ticket member
            (old, Inr oldThere, rest))
          (seat member id =>
            let (seatThere, sameShow) := its seat member
            (_, Inl byComputing, byComputing, seat, seatThere, byComputing, sameShow)),
        within = one member =>
          match member with
            | Inl isNew =>
              rewrite <- isNew then
                (show, there, isIt, rewrite countNew order found keys theatre.tickets added.many, none then arithmetic)
            | Inr old =>
              let isNew :=
                (Orders.table.makes .id).insertNew
                  (id => { id, show = number, customer, made = now })
                  theatre
                  middle
                  order
                  saved
                  one
                  old
              let (oldShow, showThere, isShow, atMost) := before.within one old
              (
                oldShow,
                showThere,
                isShow,
                rewrite countOther order one.id (arithmetic [isNew]) found keys theatre.tickets then atMost
              ),
        shows = before.shows,
        orders = keyed
      }

--| Leaving some out leaves no more of a kind.
theorem fewer ∀ (stays counts: a → Bool) (xs: List a):
    ((xs.filter stays).filter counts).length ≤ (xs.filter counts).length :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      match stays x with
        | True =>
          match counts x with
            | True => arithmetic [fewer stays counts rest]
            | False => fewer stays counts rest
        | False =>
          match counts x with
            | True => arithmetic [fewer stays counts rest]
            | False => fewer stays counts rest

theorem cancelSound ∀ (theatre after: Theatre) (id: Nat)
    (before: Sound theatre)
    (done: (cancel id).apply theatre = Ok after):
    Sound after :=
  let (middle, first, second) :=
    Sql.Write.thenSaved
      (Tickets.table.delete .order (Sql.is id))
      (Orders.table.delete .id (Sql.is id))
      theatre
      after
      done
  let orders := Sql.Table.deleteKeyed .id (Sql.is id) second
  let isMiddle := (Tickets.table.delete .order (Sql.is id)).savedIs theatre middle first
  let isAfter := (Orders.table.delete .id (Sql.is id)).savedIs middle after second
  rewrite isAfter, isMiddle at orders then
    rewrite isAfter, isMiddle then
      {
        placed = ticket member =>
          let (old, stays) := List.memFilter theatre.tickets _ member
          let (order, there, isIts, rest) := before.placed ticket old
          let isAnother: (((Sql.is id).on .id).holds order).not = True :=
            match passes: ((Sql.is id).on .id).holds order with
              | False => byComputing
              | True =>
                let itsNumber := Eq.trans isIts.flipped (Sql.isSound .id id order passes)
                Void.impossible (Bool.falseNotTrue (rewrite Sql.isFinds .order ticket itsNumber at stays then stays))
          (order, List.memFilterIntro theatre.orders _ there isAnother, isIts, rest),
        within = order member =>
          let (old, _) := List.memFilter theatre.orders _ member
          let (show, there, isIts, atMost) := before.within order old
          (show, there, isIts, Nat.leTrans _ _ _ (fewer _ _ theatre.tickets) atMost),
        shows = before.shows,
        orders = orders
      }

-- Each handler that writes

theorem openedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (title: Text) (starts: Instant) (most: Nat) (places: List Place)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcome (() => opened title starts most places)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match ran: (newShow title starts most).onModel way theatre with
          | Err _ => before
          | Ok (show, middle) =>
            let saved := Sql.Add.onModelSaved (newShow title starts most) way theatre middle show ran
            Sql.Within.forEachAdds
              (newSeat show) _
              (place now way rest saved =>
                match added: (newSeat show place).onModel way now with
                  | Err (Taken _) => before
                  | Err _ => before
                  | Ok (id, after) => saved id after (Sql.Add.onModelSaved _ way now after id added))
              places
              middle
              way.next
              (_ => Http.created [codec := Json.digits] show)
              (keys after later allowed =>
                openedSound theatre middle after title starts most show places keys before saved allowed)

--| A success says the order's number, and that order has a ticket for the
--| seat at each place asked for.
def Answered (number: Nat) (customer: Text) (asked: List Place) (theatre: Theatre):
    (came: Result (Result Response ApiError) Text) → Prop
  | Ok (Ok response) =>
    ∃ (order ∈ theatre.orders) => response = Http.created [codec := Json.digits] order.id
      ∧ order.show = number
      ∧ order.customer = customer
      ∧ (∀ (place ∈ asked) => ∃ (seat ∈ theatre.seats) => seat.show = number
        ∧ seat.isAt place = True
        ∧ (∃ (ticket ∈ theatre.tickets) => ticket.order = order.id ∧ ticket.seat = seat.id))
  | _ => Unit

theorem orderedAnswers ∀ (theatre middle after: Theatre) (number: Nat) (customer: Text) (now: Instant) (order: Nat)
    (asked: List Place) (found: List Seat) (keys: List Nat)
    (its: ∀ (seat ∈ found) => seat ∈ theatre.seats ∧ seat.show = number)
    (each: ∀ (place ∈ asked) => ∃ (seat ∈ found) => seat.isAt place = True)
    (saved: (newOrder number customer now).Allows theatre (Ok (order, middle)))
    (allowed: Sql.Add.AllowsAll (found.map (newTicket order)) middle (Ok (keys, after))):
    Answered number customer asked after (Ok (Ok (Http.created [codec := Json.digits] order))) :=
  let added := addedTickets middle after order found keys allowed
  rewrite added.left, (newOrder number customer now).savedIs theatre order middle saved then
    (
      _,
      Inl byComputing,
      byComputing,
      byComputing,
      byComputing,
      place wanted =>
        let (seat, member, isAt) := each place wanted
        let (there, sameShow) := its seat member
        (seat, there, sameShow, isAt, ticketThere order found keys theatre.tickets added.many seat member)
    )

theorem showFound ∀ (theatre: Theatre) (way: Sql.Way) (id: Nat) (show: Show)
    (found: (showById id).first.means way theatre = Some show):
    show ∈ theatre.shows ∧ show.id = id :=
  let (there, isIt) :=
    Shows.table.all.whereSound
      ((Sql.is id).on .id)
      theatre
      show
      (Sql.Query.firstFrom (showById id) way theatre show found)
  (there, Sql.isSound .id id show isIt)

--| Every seat read is the show's.
theorem seatsFound ∀ (theatre: Theatre) (way: Sql.Way) (show: Nat) (seat: Seat)
    (found: seat ∈ (seatsOf show).reading.means way theatre):
    seat ∈ theatre.seats ∧ seat.show = show :=
  let among := (seatsOf show).allowedFrom theatre _ ((seatsOf show).fetchAllowed way theatre) seat found
  let (there, isIt) := Seats.table.all.whereSound ((Sql.is show).on .show) theatre seat among
  (there, Sql.isSound .show show seat isIt)

theorem orderedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (number: Nat) (customer: Text)
    (asked: List Place) (now: Instant)
    (before: Sound theatre):
    Sql.keepsAnswering
      (theatre => Sound theatre)
      (Answered number customer asked)
      theatre
      way
      (Sql.outcome (() => ordered number customer asked now)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match found: (showById number).first.means way theatre with
          | None => (before, Trivial)
          | Some show =>
            match show.starts ≤ now with
              | True => (before, Trivial)
              | False =>
                match many: asked.length > show.most with
                  | True => (before, Trivial)
                  | False =>
                    match picked: chosen ((seatsOf number).reading.means way.asked theatre) asked with
                      | None => (before, Trivial)
                      | Some seats =>
                        match ran: (newOrder number customer now).onModel way.asked.asked theatre with
                          | Err _ => (before, Trivial)
                          | Ok (order, middle) =>
                            let saved := Sql.Add.onModelSaved (newOrder number customer now) _ theatre middle order ran
                            let (there, isIt) := showFound theatre way number show found
                            let finds := chosenFinds _ asked seats picked
                            let its: ∀ (seat ∈ seats) => seat ∈ theatre.seats ∧ seat.show = number := seat member =>
                              seatsFound theatre way.asked number seat (finds.there seat member)
                            Sql.Within.forEachAdds
                              (newTicket order) _
                              (seat now way rest saved =>
                                match added: (newTicket order seat).onModel way now with
                                  | Err _ => (before, Trivial)
                                  | Ok (id, after) => saved id after (Sql.Add.onModelSaved _ way now after id added))
                              seats
                              middle _
                              (_ => Http.created [codec := Json.digits] order)
                              (keys after later allowed =>
                                (
                                  orderedSound theatre middle after show number customer now order asked seats keys
                                      before there isIt
                                      (arithmetic [many])
                                      its
                                      finds.many
                                      saved
                                      allowed,
                                  orderedAnswers theatre middle after number customer now order asked seats keys its
                                      finds.each saved allowed
                                ))

theorem cancelledKeeps ∀ (theatre: Theatre) (way: Sql.Way) (id: Nat) (now: Instant)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcome (() => cancelled id now)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (orderById id).first.means way theatre with
          | None => before
          | Some order =>
            match (showById order.show).first.means way.asked theatre with
              | None => before
              | Some show =>
                match show.starts ≤ now with
                  | True => before
                  | False =>
                    match saved: (cancel id).apply theatre with
                      | Ok after => cancelSound theatre after id before saved
                      | Err _ => before

-- The service

theorem weaker ∀ (pieces: Sql.Pieces db a) (rule: db → Prop) (strong weak: db → a → Prop)
    (gives: ∀ (left: db) (answer: a) => strong left answer → weak left answer) (kept: pieces.Keeps rule strong):
    pieces.Keeps rule weak :=
  match pieces with
    | Last left answer => gives left answer kept
    | Then left rest => (kept.left, now holds => weaker (rest now) rule strong weak gives (kept.right now holds))

--| A program that keeps the rule and a promise about its answer keeps the rule.
theorem ruleOnly ∀ [rule: db → Prop] [holds: db → a → Prop] [start: db] [way: Sql.Way]
    [prog: () → {Sql db} a] (kept: Sql.keepsAnswering rule holds start way prog):
    Sql.keeps rule start way prog :=
  weaker _ rule _ _ (left answer both => both.left) kept

theorem showPostedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (asked: ShowAsked)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcome (() => showPosted asked)) :=
  match asked.most.toNat == 0 with
    | True => before
    | False =>
      match asked.rows.isEmpty ∨ asked.rows.length > 50 with
        | True => before
        | False =>
          match asked.rows.any (row => row.seats.toNat == 0 ∨ row.seats.toNat > 100) with
            | True => before
            | False =>
              openedKeeps theatre way asked.title asked.starts asked.most.toNat (asked.rows.flatMap .places) before

--| A success to `POST /orders` means that there is an order of that number,
--| with a ticket for each seat asked for.
theorem orderPostedKeeps ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (asked: OrderAsked)
    (before: Sound theatre):
    Sql.keepsAnswering
      (theatre => Sound theatre)
      (Answered asked.show.toNat asked.customer (asked.seats.map .place))
      theatre
      way
      (Sql.outcomeAt now (() => orderPosted asked)) :=
  match (asked.seats.map .place).isEmpty with
    | True => (before, Trivial)
    | False =>
      match (asked.seats.map .place).isDistinct with
        | False => (before, Trivial)
        | True =>
          Sql.keepsAnsweringWithClock
            (orderedKeeps theatre way asked.show.toNat asked.customer (asked.seats.map .place) now before)

theorem freeReads ∀ (show: Nat): Sql.OnlyReads (() => freeListed show) := rule => cases then Sql.Steps.transaction cases

theorem everyRequestSound ∀ (theatre: Theatre) (way: Sql.Way) (now: Instant) (request: Request)
    (before: Sound theatre):
    Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => respond request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps (theatre => Sound theatre) theatre way (Sql.outcomeAt now (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (asked => Sql.keepsWithClock (showPostedKeeps theatre way asked before))
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (asked => ruleOnly (orderPostedKeeps theatre way now asked before)) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _
        (id => Sql.keepsWithClock (cancelledKeeps theatre way id now before))
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (show => (freeReads show).withClock.keeps before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((first, last) => before) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )

--| However many requests come, whatever their clocks say, and however what
--| they do to the database falls between one another, the rules hold.
theorem everyMixtureSound ∀ (theatre: Theatre) (turns: List (Sql.Turn (Instant, Request)))
    (before: Sound theatre):
    Sound (Sql.mixed ((now, request) => Sql.outcomeAt now (() => respond request)) theatre turns).now :=
  Sql.everyMixtureKeeps
    (theatre => Sound theatre) _
    theatre
    turns
    ((now, request) way theatre before => everyRequestSound theatre way now request before)
    before
