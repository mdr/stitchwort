namespace Gym.Rules
-- What is proved of every request to the service, whatever Mollie answers.
import Std (
  Bool,
  Clock,
  Crypto,
  Effect,
  Eq,
  Fail,
  Http,
  Instant,
  List,
  Nat,
  Option,
  Result,
  Secret,
  Sql,
  Text,
  Throw,
  Void
)
import Std.Http.Fit (Fits)
import Std.Http (ApiError, Client, Request, Response, Route, Status)
import Std.Http.Problem (Refused)
import Gym.Api (Ask, Calls, Standing, ToPay)
import Gym.Data (..)
import Gym.Data (Bookings, Classes, People)
import Gym.Mollie (Payment, Shop, Word)
import Gym.Service (..)
import Gym.Data (Standing.givenBack, Standing.takesPlace)

--| How much of a class's room a booking takes: a place or nothing.
def takes (class: Nat) (booking: Booking): Nat := if booking.standing.takesPlace && booking.class == class then 1 else 0

--| No class has more places held and paid than it has.
type Roomy (gym: Gym): Prop = {
  room: ∀ (class ∈ gym.classes) => gym.bookings.sumBy (takes class.id) ≤ class.places,
  keyed: Classes.table.Keyed gym
}

--| A change of bookings that gives none of them a place it hadn't leaves no class overfull.
theorem setFits ∀ (gym after: Gym) (changes: List (Sql.Change Booking)) (which: Sql.Condition Booking)
    (less: ∀ (class: Nat) (booking: Booking) => which.holds booking = True
      → takes class (Sql.Change.all changes booking) ≤ takes class booking)
    (before: Roomy gym)
    (done: (Bookings.table.setThat changes which).apply gym = Ok after):
    Roomy after :=
  rewrite (Bookings.table.setThat changes which).savedIs gym after done then
    {
      room = class there =>
        let each: ∀ (booking: Booking) => takes class.id
          (if which.holds booking then Sql.Change.all changes booking else booking)
          ≤ takes class.id booking :=
          booking =>
            match holds: which.holds booking with
              | True => less class.id booking holds
              | False => arithmetic
        let change := (booking: Booking) => if which.holds booking then Sql.Change.all changes booking else booking
        let fewer: (gym.bookings.map change).sumBy (takes class.id) ≤ gym.bookings.sumBy (takes class.id) :=
          rewrite List.sumByMap gym.bookings (takes class.id) change then List.sumByLe gym.bookings _ _ each
        arithmetic [before.room class there, fewer],
      keyed = before.keyed
    }

theorem payAtFits ∀ (member id: Nat) (payment checkout: Text):
    (payAt member id payment checkout).Keeps (gym => Roomy gym) :=
  gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done

theorem letGoFits ∀ (moment: Instant): (letGo moment).Keeps (gym => Roomy gym) := gym after before done =>
  setFits gym after [Sql.to .standing Released] _ (class booking _ => arithmetic) before done

theorem movedFits ∀ (id: Nat) (from to: Standing)
    (less: to.takesPlace = True → from.takesPlace = True):
    (moved id from to).Keeps (gym => Roomy gym) :=
  gym after before done =>
    setFits gym after _ _
      (class booking holds =>
        let stands: booking.standing = from := match byId: booking.id == id, same: booking.standing == from with
          | _, True => same.read
          | True, False => Void.impossible (Bool.falseNotTrue holds)
        match gives: to.takesPlace with
          | True =>
            let had: booking.standing.takesPlace = True := rewrite stands then less gives
            rewrite had then arithmetic
          | False => arithmetic)
      before
      done

--| What the database counts for a class is what the rule adds up.
theorem takenIs ∀ (class: Nat) (gym: Gym): (placesTaken class).value gym = gym.bookings.sumBy (takes class) :=
  let each: ∀ (booking: Booking) => (if ((Sql.is class).on .class).holds booking then
                                       (if booking.standing.takesPlace then 1 else 0)
                                     else 0)
    = takes class booking :=
    booking =>
      match booking.class == class, booking.standing.takesPlace with
        | True, True => byComputing
        | True, False => byComputing
        | False, True => byComputing
        | False, False => byComputing
  Eq.trans
    ((Bookings.table.all |> .whereIs .class class).countWhere
      ((Sql.isIn taking).on .standing)
      (.standing.takesPlace)
      gym
      (booking =>
        match booking.standing with
          | Held => byComputing
          | Standing.Paid => byComputing
          | Released => byComputing
          | Refunding => byComputing
          | Refunded => byComputing))
    (rewrite List.sumByFilter then List.sumByCong gym.bookings _ _ each)

theorem holdFits ∀ (gym after: Gym) (lesson: Class) (class member id: Nat) (now: Instant)
    (before: Roomy gym)
    (there: lesson ∈ gym.classes)
    (its: lesson.id = class)
    (free: ((placesTaken class).value gym ≥ lesson.places) = False)
    (done: (holding class member lesson.cents now).Allows gym (Ok (id, after))):
    Roomy after :=
  let same: after.classes = gym.classes := rewrite (holding class member lesson.cents now).savedIs gym id after done
  {
    room = each listed =>
      let known: each ∈ gym.classes := rewrite <- same then listed
      let added := Bookings.table.addSum (takes each.id) done
      match mine: class == each.id with
        | True =>
          let isIt: lesson = each :=
            Classes.table.sameRow .id before.keyed there known arithmetic byComputing byComputing
          let number: class = each.id := arithmetic
          rewrite takenIs, isIt, number at free then arithmetic
        | False => arithmetic [before.room each known],
    keyed = rewrite (holding class member lesson.cents now).savedIs gym id after done then before.keyed
  }

--| What a handler does after a transaction, each step keeping the rule: from the state that the transaction left.
theorem goesOnFrom ∀ [a: Type] [rule: Gym → Prop] [now: Instant]
    [answers: Client.Answers] [rest: () → {Client, Clock, Sql Gym, Fail, Throw ApiError} a]
    (steps: Sql.StepsCalling rule rest)
    (left: Gym) (way: Sql.Way) (kept: rule left):
    (Sql.piecesFrom (Sql.outcomeAt now (Sql.Stepping.answered answers 0 rest)) {
      world = { now = left, kept = [], way },
      used = True
    }).Keeps rule
      (left _ => rule left) :=
  let service := Sql.Stepping.answered answers 0 rest
  Sql.Stepping.keepsFrom rule _
    (Effect.Always.tree (x => Unit) _ (Effect.alwaysUnit _))
    { world = { now = left, kept = [], way }, used = True }
    (kept, (state none => Void.impossible none))
    (Sql.StepsWithClock.handled False rule now 0 service
      (Effect.Always.tree (x => Unit) (service ()) (Effect.alwaysUnit (service ())))
      (steps answers 0))

theorem reservedThen ∀ [rule: Gym → Prop] [mayBe: Nat → Prop] (gym: Gym) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (request: Request) (class: Nat)
    (next: Booking → {Client, Clock, Sql Gym, Fail, Throw ApiError} ToPay) (before: rule gym)
    (adds: ∀ (after: Gym) (lesson: Class) (member id: Nat) => lesson ∈ gym.classes
      → lesson.id = class
      → ((placesTaken class).value gym ≥ lesson.places) = False
      → (holding class member lesson.cents now).Allows gym (Ok (id, after))
      → rule after)
    (knows: ∀ (token: Secret) (person: Person) => request.bearer = Some token
      → person ∈ gym.people
      → person.hash = Crypto.sha256Hex token.reveal
      → mayBe person.id)
    (goesOn: ∀ (booking: Booking) => mayBe booking.member
      → Sql.StepsCalling rule (() => Calls.book.write (next booking))):
    Sql.keeps rule gym way
      (Sql.outcomeAt now
        (Sql.Stepping.answered answers 0 (() => Calls.book.write (next (reservedFor request now class))))) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (personBy (Crypto.sha256Hex token.reveal)).first.means way gym with
          | None => before
          | Some person =>
            let (isOne, hash) :=
              People.table.all.firstWhereIs .hash (Crypto.sha256Hex token.reveal) way gym person found
            let signed: mayBe person.id := knows token person bearer isOne hash
            match there: (classById class).first.means way.asked gym with
              | None => before
              | Some lesson =>
                match mine: (placeOf class person.id).first.means way.asked.asked gym with
                  | Some booking =>
                    match booking.standing == Standing.Paid with
                      | True => before
                      | False =>
                        let (_, isTheirs) :=
                          Bookings.table.all.whereIs .class class
                            |> .where .standing (Sql.isIn taking)
                            |> .firstWhereIs .member person.id way.asked.asked gym booking mine
                        goesOnFrom
                          [rule := rule]
                          [now := now]
                          [answers := answers]
                          (goesOn booking (rewrite isTheirs then signed))
                          gym
                          way.asked.asked.asked
                          before
                  | None =>
                    match begun: lesson.starts ≤ now with
                      | True => before
                      | False =>
                        match full: (placesTaken class).value gym ≥ lesson.places with
                          | True => before
                          | False =>
                            match ran: (holding class person.id lesson.cents now).onModel way.asked.asked.asked.asked
                                gym with
                              | Err _ => before
                              | Ok (id, after) =>
                                let (isListed, number) :=
                                  Classes.table.all.firstWhereIs .id class way.asked gym lesson there
                                let kept: rule after :=
                                  adds after lesson person.id id isListed number full
                                    (Sql.Add.onModelSaved _ _ gym after id ran)
                                goesOnFrom
                                  [rule := rule]
                                  [now := now]
                                  [answers := answers]
                                  (goesOn (placeHeld class person.id lesson.cents now id) signed)
                                  after
                                  way.asked.asked.asked.asked.next
                                  kept

theorem pricedSteps ∀ [rule: Gym → Prop] (shop: Shop) (booking: Booking)
    (pays: ∀ (payment checkout: Text) => (payAt booking.member booking.id payment checkout).Keeps rule):
    Sql.StepsCalling rule (() => priced shop booking) :=
  match known: booking.checkout with
    | Some _ => _ _ => byComputing
    | None => Sql.StepsCalling.call [call := () => shop.ask booking.id booking.cents] [next := payable booking] (match
      | Err _ => _ _ _ => byComputing
      | Ok payment =>
        match payment.links.checkout with
          | None => _ _ _ => byComputing
          | Some link => _ _ now kept =>
            (pays payment.id link.href).step kept (saved := byComputing) (refused := _ => .impossible))

theorem thenKeeps ∀ [rule: Gym → Prop] [one two: Sql.Write Gym] (first: one.Keeps rule) (second: two.Keeps rule):
    (one.then two).Keeps rule :=
  gym after before done =>
    let (middle, saved, savedToo) := Sql.Write.thenSaved one two gym after done
    second middle after (first gym middle before saved) savedToo

theorem notedFits ∀ (id: Nat) (payment: Text) (said: Word): (noted id payment said).Keeps (gym => Roomy gym) :=
  gym after before done =>
    setFits gym after
      [Sql.to .payment (Some payment), Sql.to .said (Some said)] _
      (class booking _ => arithmetic)
      before
      done

--| What Mollie said keeps the first rule, whatever it said.
theorem settledFits ∀ (id: Nat) (payment: Text) (said: Word): (settled id payment said).Keeps (gym => Roomy gym) :=
  let note := notedFits id payment said
  match said with
    | Word.Paid =>
      thenKeeps
        (thenKeeps note (movedFits id Released Refunding (moot => moot)))
        (movedFits id Held Standing.Paid (_ => byComputing))
    | Canceled => thenKeeps note (movedFits id Held Released (_ => byComputing))
    | Expired => thenKeeps note (movedFits id Held Released (_ => byComputing))
    | Failed => thenKeeps note (movedFits id Held Released (_ => byComputing))
    | Open => note
    | Pending => note
    | Authorized => note
    | Other _ => note

theorem movedOfFits ∀ (member id: Nat) (from: Standing):
    (movedOf member id from from.givenBack).Keeps (gym => Roomy gym) :=
  match from with
    | Held => gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done
    | Standing.Paid => gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done
    | Released => gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done
    | Refunding => gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done
    | Refunded => gym after before done => setFits gym after _ _ (class booking _ => arithmetic) before done

--| Giving a booking back keeps a rule, if the write does for whoever may give it back.
theorem cancelledSteps ∀ [rule: Gym → Prop] (request: Request) (id: Nat)
    (cancels: ∀ (now: Gym) (token: Secret) (person: Person) (booking: Booking) => rule now
      → request.bearer = Some token
      → person ∈ now.people
      → person.hash = Crypto.sha256Hex token.reveal
      → (person.role != Staff && booking.member != person.id) = False
      → (movedOf booking.member booking.id booking.standing booking.standing.givenBack).Keeps rule):
    Sql.Steps rule (() => signedIn request (cancelled id)) :=
  Sql.Steps.transaction
    (match bearer: request.bearer with
      | None => .impossible
      | Some token => now way kept =>
        match found: (personBy (Crypto.sha256Hex token.reveal)).first.means way now with
          | None => .impossible
          | Some person =>
            let (isOne, hash) :=
              People.table.all.firstWhereIs .hash (Crypto.sha256Hex token.reveal) way now person found
            later way keptToo =>
              match (bookingById id).first.means way later with
                | None => .impossible
                | Some booking =>
                  match theirs: person.role != Staff && booking.member != person.id with
                    | True => .impossible
                    | False => at keptThen =>
                      (cancels now token person booking kept bearer isOne hash theirs).step keptThen
                        (saved := byComputing)
                        (refused := _ => .impossible))

--| The hook keeps a rule that every settling keeps, whatever it is sent and whatever Mollie answers.
theorem hookedSteps ∀ [rule: Gym → Prop] (shop: Shop) (form: List (Text, Text))
    (settles: ∀ (id: Nat) (payment: Text) (said: Word) => (settled id payment said).Keeps rule):
    Sql.StepsCalling rule (() => hooked shop form) :=
  match form.find (.fst == "id") with
    | None => _ _ _ => byComputing
    | Some (_, id) => Sql.StepsCalling.call [call := () => shop.payment id] [next := told] (match
      | Ok payment =>
        Sql.StepsCalling.noCallsOrClock
          (match payment.booking with
            | None => byComputing
            | Some booking => now kept =>
              (settles booking payment.id payment.status).step kept
                (saved := byComputing)
                (refused := _ => .impossible))
      | Err (Refused response _) =>
        match response.status == Status.notFound with
          | True => _ _ => byComputing
          | False => _ _ _ => byComputing
      | Err problem => _ _ _ => byComputing)

theorem listedReads ∀ (rule: Gym → Prop) (ask: Ask): Sql.Steps rule (() => listed ask) := cases

theorem mineReads ∀ (rule: Gym → Prop) (request: Request): Sql.Steps rule (() => signedIn request mine) :=
  Sql.Steps.transaction
    (match request.bearer with
      | None => .impossible
      | Some token => now way kept =>
        match (personBy (Crypto.sha256Hex token.reveal)).first.means way now with
          | None => .impossible
          | Some person => _ _ _ => byComputing)

theorem everybodysReads ∀ (rule: Gym → Prop) (request: Request): Sql.Steps rule (() => signedIn request everybodys) :=
  Sql.Steps.transaction
    (match request.bearer with
      | None => .impossible
      | Some token => now way kept =>
        match (personBy (Crypto.sha256Hex token.reveal)).first.means way now with
          | None => .impossible
          | Some person =>
            match person.role != Staff with
              | True => .impossible
              | False => _ _ _ => byComputing)

--| A handler that begins by reading the clock is, at the time `now`, the rest of it from `now` on.
theorem fromTheClock ∀ [a: Type] [rule: Gym → Prop] [gym: Gym] [way: Sql.Way] [now: Instant] [answers: Client.Answers]
    (rest: Instant → {Client, Clock, Sql Gym, Fail, Throw ApiError} a)
    (kept: Sql.keeps rule gym way (Sql.outcomeAt now (Sql.Stepping.answered answers 0 (() => rest now)))):
    Sql.keeps rule gym way (Sql.outcomeAt now (Sql.Stepping.answered answers 0 (() => rest (Clock.now ())))) :=
  kept

theorem answeredGiven ∀ [a: Type] [rule: Gym → Prop] [gym: Gym] [way: Sql.Way] [now: Instant] [answers: Client.Answers]
    (prog: () → {Client, Clock, Sql Gym, Fail, Throw ApiError} a)
    (kept: Sql.keeps rule gym way (Sql.outcomeAt now (Sql.Stepping.answered answers 0 prog))):
    Sql.keeps rule gym way (Sql.outcomeAt now (() => Client.given answers prog)) :=
  kept

theorem bookedKeeps ∀ [rule: Gym → Prop] [mayBe: Nat → Prop] (shop: Shop) (request: Request) (class: Nat) (gym: Gym)
    (way: Sql.Way) (now: Instant) (answers: Client.Answers) (before: rule gym)
    (knows: ∀ (token: Secret) (person: Person) => request.bearer = Some token
      → person ∈ gym.people
      → person.hash = Crypto.sha256Hex token.reveal
      → mayBe person.id)
    (adds: ∀ (after: Gym) (lesson: Class) (member id: Nat) => lesson ∈ gym.classes
      → lesson.id = class
      → ((placesTaken class).value gym ≥ lesson.places) = False
      → (holding class member lesson.cents now).Allows gym (Ok (id, after))
      → rule after)
    (pays: ∀ (member id: Nat) (payment checkout: Text) => mayBe member → (payAt member id payment checkout).Keeps rule):
    Sql.keeps rule gym way
      (Sql.outcomeAt now (Sql.Stepping.answered answers 0 (() => Calls.book.write (booked shop request class)))) :=
  let rest := (moment: Instant) => Calls.book.write (priced shop (reservedFor request moment class))
  let held: Sql.keeps rule gym way (Sql.outcomeAt now (Sql.Stepping.answered answers 0 (() => rest now))) :=
    reservedThen gym way now answers request class
      (next := priced shop)
      before
      (knows := knows)
      (adds := adds)
      (goesOn := booking signed =>
        Sql.StepsCalling.mapAnswer
          (pricedSteps shop booking (payment checkout => pays booking.member booking.id payment checkout signed)))
  let clocked: Sql.keeps rule gym way
    (Sql.outcomeAt now (Sql.Stepping.answered answers 0 (() => rest (Clock.now ())))) :=
    fromTheClock rest held
  clocked

--| Any rule that the service's writes keep is kept by every request, whatever Mollie answers. `mayBe` is what the
--| rule says of the number of whoever is signed in.
theorem everyRequest ∀ [rule: Gym → Prop] [mayBe: Nat → Prop] (shop: Shop) (request: Request) (gym: Gym) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers) (before: rule gym)
    (knows: ∀ (token: Secret) (person: Person) => request.bearer = Some token
      → person ∈ gym.people
      → person.hash = Crypto.sha256Hex token.reveal
      → mayBe person.id)
    (adds: ∀ (after: Gym) (lesson: Class) (class member id: Nat) => lesson ∈ gym.classes
      → lesson.id = class
      → ((placesTaken class).value gym ≥ lesson.places) = False
      → (holding class member lesson.cents now).Allows gym (Ok (id, after))
      → rule after)
    (pays: ∀ (member id: Nat) (payment checkout: Text) => mayBe member → (payAt member id payment checkout).Keeps rule)
    (cancels: ∀ (now: Gym) (token: Secret) (person: Person) (booking: Booking) => rule now
      → request.bearer = Some token
      → person ∈ now.people
      → person.hash = Crypto.sha256Hex token.reveal
      → (person.role != Staff && booking.member != person.id) = False
      → (movedOf booking.member booking.id booking.standing booking.standing.givenBack).Keeps rule)
    (settles: ∀ (form: List (Text, Text)) (id: Nat) (payment: Text) (said: Word) => hookPath.read request request.path
      = Fits (form, [])
      → (settled id payment said).Keeps rule):
    Sql.keeps rule gym way (Sql.outcomeAt now (() => Client.given answers (() => respond shop request))) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule gym way (Sql.outcomeAt now (() => Client.given answers (() => answer ()))))
    (error => before)
    (
      Route.handles (ask =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (listedReads rule ask))).keeps before),
      Route.handles (class =>
        answeredGiven _
          (bookedKeeps shop request class gym way now answers before knows
            (after lesson member id => adds after lesson class member id)
            pays)),
      Route.handles (id =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (cancelledSteps request id cancels))).keeps
            before),
      Route.handles (_ =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (mineReads rule request))).keeps before),
      Route.handles (_ =>
        (Sql.StepsCalling.mapAnswer (Sql.StepsCalling.noCallsOrClock (everybodysReads rule request))).keeps before),
      Route.handlesRead (form read =>
        (hookedSteps shop form (id payment said => settles form id payment said read)).keeps before),
      ()
    )

--| No request leaves a class overfull, whatever Mollie answers.
theorem neverOverfull ∀ (shop: Shop) (request: Request) (gym: Gym) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Roomy gym):
    Sql.keeps
      (gym => Roomy gym)
      gym
      way
      (Sql.outcomeAt now (() => Client.given answers (() => respond shop request))) :=
  everyRequest
    [rule := gym => Roomy gym]
    [mayBe := _ => Unit]
    shop
    request
    gym
    way
    now
    answers
    before
    (knows := _ _ _ _ _ => ())
    (adds := after lesson class member id isListed number free done =>
      holdFits gym after lesson class member id now before isListed number free done)
    (pays := member id payment checkout _ => payAtFits member id payment checkout)
    (cancels := _ _ _ booking _ _ _ _ _ => movedOfFits booking.member booking.id booking.standing)
    (settles := _ id payment said _ => settledFits id payment said)

--| Who sent the request: somebody whose token it carries.
def Sent (request: Request) (person: Person): Prop :=
  ∃ (token: Secret) => request.bearer = Some token ∧ person.hash = Crypto.sha256Hex token.reveal

--| The booking is there as it is written here, and whoever is `caller` is a member and not the one who made it.
type Apart (booking: Booking) (caller: Person → Prop) (gym: Gym): Prop = {
  there: booking ∈ gym.bookings,
  others: ∀ (person ∈ gym.people) => caller person → person.role = Member ∧ person.id ≠ booking.member
}

--| A change of bookings that doesn't pick this one leaves it as it is.
theorem setApart ∀ (booking: Booking) (caller: Person → Prop) (gym after: Gym)
    (changes: List (Sql.Change Booking)) (which: Sql.Condition Booking)
    (not: which.holds booking = False)
    (before: Apart booking caller gym)
    (done: (Bookings.table.setThat changes which).apply gym = Ok after):
    Apart booking caller after :=
  rewrite (Bookings.table.setThat changes which).savedIs gym after done then
    {
      there =
        let same: (if which.holds booking then Sql.Change.all changes booking else booking) = booking := rewrite not
        rewrite <- same then
          List.memMap gym.bookings booking before.there (each =>
            if which.holds each then Sql.Change.all changes each else each),
      others = before.others
    }

--| A write that names a booking's number and its member picks nobody else's.
theorem notTheirs ∀ (booking: Booking) (member id: Nat)
    (apart: member ≠ booking.member):
    (((Sql.is id).on .id).and ((Sql.is member).on .member)).holds booking = False :=
  match byNumber: booking.id == id, byMember: booking.member == member with
    | _, True => Void.impossible (apart (byMember.read.flipped))
    | True, False => byComputing
    | False, False => byComputing

theorem notTheirsSo ∀ (booking: Booking) (member id: Nat) (from: Standing)
    (apart: member ≠ booking.member):
    ((((Sql.is id).on .id).and ((Sql.is member).on .member)).and ((Sql.is from).on .standing)).holds booking = False :=
  match byNumber: booking.id == id, byMember: booking.member == member, so: booking.standing == from with
    | _, True, _ => Void.impossible (apart byMember.read.flipped)
    | True, False, True => byComputing
    | True, False, False => byComputing
    | False, False, True => byComputing
    | False, False, False => byComputing

--| A request that isn't the hook's, from a member, leaves a booking of somebody else's as it was, whatever it asks
--| and whatever Mollie answers.
theorem othersUntouched ∀ (booking: Booking) (shop: Shop) (request: Request) (gym: Gym) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Apart booking (Sent request) gym)
    (notMollie: ∀ (form: List (Text, Text)) => hookPath.read request request.path ≠ Fits (form, [])):
    Sql.keeps
      (gym => Apart booking (Sent request) gym)
      gym
      way
      (Sql.outcomeAt now (() => Client.given answers (() => respond shop request))) :=
  everyRequest
    [rule := gym => Apart booking (Sent request) gym]
    [mayBe := id => id ≠ booking.member]
    shop
    request
    gym
    way
    now
    answers
    before
    (knows := token person bearer isOne hash => (before.others person isOne (Witness token (bearer, hash))).right)
    (adds := after lesson class member id _ _ _ done =>
      rewrite (holding class member lesson.cents now).savedIs gym id after done then
        { there = Inr before.there, others = before.others })
    (pays := member id payment checkout apart gym after before done =>
      setApart booking (Sent request) gym after _ _ (notTheirs booking member id apart) before done)
    (cancels := at token person theirs kept bearer isOne hash may =>
      let (isMember, isOther) := kept.others person isOne (Witness token (bearer, hash))
      let own: theirs.member = person.id := match same: theirs.member == person.id with
        | True => same.read
        | False => Void.impossible (Bool.falseNotTrue (rewrite isMember at may then may.flipped))
      gym after before done =>
        setApart booking
          (Sent request)
          gym
          after _ _
          (notTheirsSo booking theirs.member theirs.id theirs.standing (rewrite own then isOther))
          before
          done)
    (settles := form _ _ _ read => Void.impossible (notMollie form read))
