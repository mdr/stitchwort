namespace Gym.Data
-- The gym's tables, and every query and write the service and its worker make.
import Std (Instant, List, Nat, Option, Spelling, Sql, Text)
import Gym.Api (Ask, Standing)
import Gym.Mollie (Word)

type Role = | Member | Staff

def Role.spelling: Spelling Role :=
  Spelling.of (match
    | Member => "member"
    | Staff => "staff")

instance Role.stored: Sql.Stored Role := Role.spelling.stored

--| Somebody who may sign in. `hash` is the SHA-256 of their token, which is kept nowhere.
@[sql]
type Person = { id: Nat, name: Text, role: Role, hash: Text }

@[sql]
type Class = { id: Nat, name: Text, starts: Instant, places: Nat, cents: Nat }

--| A place in a class, held at `held`. `payment`, `checkout` and `said` are Mollie's: its name for the payment,
--| where the member pays, and the last status it told us.
@[sql]
type Booking = {
  id: Nat,
  class: Nat,
  member: Nat,
  held: Instant,
  cents: Nat,
  standing: Standing,
  payment: Option Text,
  checkout: Option Text,
  said: Option Word
}

type Gym = { people: List Person, classes: List Class, bookings: List Booking }

def Gym.classOf: Sql.Link Gym Booking Class := Sql.link .bookings .class (to := .classes) (key := .id)
def Gym.memberOf: Sql.Link Gym Booking Person := Sql.link .bookings .member (to := .people) (key := .id)

def People.table: Sql.Table Gym Person :=
  Sql.table .people (key := .id) |> .withMade .id |> .withUnique .hash |> .referredToBy Gym.memberOf

def Classes.table: Sql.Table Gym Class := Sql.table .classes (key := .id) |> .withMade .id |> .referredToBy Gym.classOf

def Bookings.table: Sql.Table Gym Booking :=
  Sql.table .bookings (key := .id) |> .withMade .id |> .refersBy Gym.classOf |> .refersBy Gym.memberOf

--| Whether a booking that stands so takes a place in its class.
def Standing.takesPlace: Standing → Bool
  | Held => True
  | Standing.Paid => True
  | Released => False
  | Refunding => False
  | Refunded => False

--| How a booking stands once it is given back: one that was paid has its money to come.
def Standing.givenBack: Standing → Standing
  | Held => Released
  | Standing.Paid => Refunding
  | Released => Released
  | Refunding => Refunding
  | Refunded => Refunded

def taking: List Standing := Standing.spelling.values.filter .takesPlace

--| How many places of a class are held or paid.
def placesTaken (class: Nat): Sql.One Gym Nat :=
  Bookings.table.all |> .whereIs .class class |> .where .standing (Sql.isIn taking) |> .total Sql.count

--| The places taken in each of these classes. A class with none has no row.
def takenIn (classes: List Nat): Sql.Query Gym Booking :=
  Bookings.table.all |> .where .class (Sql.isIn classes) |> .where .standing (Sql.isIn taking)

def personBy (hash: Text): Sql.Query Gym Person := People.table.all |> .whereIs .hash hash

def classById (id: Nat): Sql.Query Gym Class := Classes.table.all |> .whereIs .id id

def bookingById (id: Nat): Sql.Query Gym Booking := Bookings.table.all |> .whereIs .id id

--| The booking with which a member has a place in a class now.
def placeOf (class member: Nat): Sql.Query Gym Booking :=
  Bookings.table.all |> .whereIs .class class |> .where .standing (Sql.isIn taking) |> .whereIs .member member

--| Bookings, the newest first: one member's, or everybody's.
def bookingsOf (member: Option Nat): Sql.Ordered Gym Booking Booking :=
  Bookings.table.all |> .whereGiven .member Sql.is member |> .ordered (Sql.descending .id)

def Ask.listed (ask: Ask): Sql.Ordered Gym Class Class :=
  Classes.table.all
    |> .whereGiven .starts Sql.atLeast (ask.from.map (day => Instant.at day 0 0 0))
    |> .orderBy .starts
    |> .thenBy (Sql.ascending .id)

--| A place just held, under the number the database gave it.
def placeHeld (class member cents: Nat) (now: Instant) (id: Nat): Booking :=
  { id, class, member, held = now, cents, standing = Held, payment = None, checkout = None, said = None }

def holding (class member cents: Nat) (now: Instant): Sql.Add Gym :=
  Bookings.table.add (placeHeld class member cents now)

--| Moves a booking on, if it still stands as `from`.
def moved (id: Nat) (from to: Standing): Sql.Write Gym :=
  Bookings.table.setThat [Sql.to .standing to] (((Sql.is id).on .id).and ((Sql.is from).on .standing))

--| Moves a member's booking on, if it still stands as `from`.
def movedOf (member id: Nat) (from to: Standing): Sql.Write Gym :=
  Bookings.table.setThat
    [Sql.to .standing to]
    ((((Sql.is id).on .id).and ((Sql.is member).on .member)).and ((Sql.is from).on .standing))

--| Writes down where a member pays for a booking of theirs.
def payAt (member id: Nat) (payment checkout: Text): Sql.Write Gym :=
  Bookings.table.setThat
    [Sql.to .payment (Some payment), Sql.to .checkout (Some checkout)]
    (((Sql.is id).on .id).and ((Sql.is member).on .member))

--| Writes down what Mollie said of the payment for a booking.
def noted (id: Nat) (payment: Text) (said: Word): Sql.Write Gym :=
  Bookings.table.setThat [Sql.to .payment (Some payment), Sql.to .said (Some said)] ((Sql.is id).on .id)

--| What Mollie's word means for a booking. The money of one that was let go before is on its way back: its place
--| may be somebody else's by now. A word that is neither good nor bad news, or that we don't know, is only noted.
def settled (id: Nat) (payment: Text) (said: Word): Sql.Write Gym :=
  let note := noted id payment said
  match said with
    | Word.Paid => note |> .then (moved id Released Refunding) |> .then (moved id Held Standing.Paid)
    | Canceled => note |> .then (moved id Held Released)
    | Expired => note |> .then (moved id Held Released)
    | Failed => note |> .then (moved id Held Released)
    | Open => note
    | Pending => note
    | Authorized => note
    | Other _ => note

--| Lets go of every place held since `before` or longer.
def letGo (before: Instant): Sql.Write Gym :=
  Bookings.table.setThat [Sql.to .standing Released] (((Sql.atMost before).on .held).and ((Sql.is Held).on .standing))

def standingSo (standing: Standing): Sql.Ordered Gym Booking Booking :=
  Bookings.table.all |> .whereIs .standing standing |> .orderBy .id

def Tables.all: List Sql.Described := [People.table.described, Classes.table.described, Bookings.table.described]
