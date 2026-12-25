-- A write that clashes with a row its transaction can't see (clash.sh):
--
--   stitchwort run clash.sw -- PORT CASE [ACCEPTED ...]
--
-- Each case reads, lets a rival write, and then writes. The rival is
-- another connection, which the server itself makes in the statement
-- `select rival('…')`: so what the rival did is always saved before the
-- program's next statement, and never seen by the transaction it is in.
import Std (Clock, Entropy, Fail, IO, List, Nat, Net, Option, Postgres, Result, Sql, Text, Throw)
import Std.Sql.Answer (Cells)
import Std.Sql.Kind (IntegerKind, TextKind)

@[sql]
type Team = { id: Nat }

@[sql]
type Person = { id: Nat, email: Text, team: Option Nat }

@[sql]
type Booking = { id: Nat, room: Nat, starts: Nat, ends: Nat }

@[sql]
type Slot = { id: Nat, day: Nat, room: Nat }

type Club = {
  teams: List Team,
  people: List Person,
  bookings: List Booking,
  slots: List Slot
}

def memberOf: Sql.Link Club Person Team := Sql.link .people .team (to := .teams) (key := .id)

def Teams.table: Sql.Table Club Team := Sql.table .teams (key := .id) |> .referredToBy memberOf

def People.table: Sql.Table Club Person := Sql.table .people (key := .id) |> .withUnique (.email) |> .refersBy memberOf

def Bookings.table: Sql.Table Club Booking := Sql.table .bookings (key := .id)

def Slots.table: Sql.Table Club Slot :=
  let plain: Sql.Table Club Slot := Sql.table .slots (key := .id)
  { plain | unique = [{ fields = [Sql.field (.day), Sql.field (.room)] }] }

def number (name: Text): Sql.Schema.Column := { name, kind = IntegerKind, nullable = False }

def schema: Sql.Schema := {
  tables = [
    { name = "teams", columns = [number "id"], key = ["id"], unique = [], references = [] },
    {
      name = "people",
      columns = [
        number "id",
        { name = "email", kind = TextKind, nullable = False },
        { name = "team", kind = IntegerKind, nullable = True }
      ],
      key = ["id"],
      unique = [["email"]],
      references = [{ column = "team", target = "teams", key = "id" }]
    },
    {
      name = "bookings",
      columns = [number "id", number "room", number "starts", number "ends"],
      key = ["id"],
      unique = [],
      references = []
    },
    {
      name = "slots",
      columns = [number "id", number "day", number "room"],
      key = ["id"],
      unique = [["day", "room"]],
      references = []
    }
  ]
}

--| How many rows a statement of this file's gives.
def rows (text: Text): {Sql Club, Fail} Nat := match Sql.ask { text, values = [] } with
  | Cells _ found => found.length
  | Sql.Answer.Broken why => Fail.fail why
  | _ => Fail.fail "the model answered"

def rival (text: Text): {Sql Club, Fail} () :=
  let _ := rows "select rival('${text}')"
  ()

def told: (saved: Result () Sql.Clash) → Text
  | Ok _ => "saved"
  | Err clash => "${clash}"

--| Reads what is in the way, lets the rival write, writes, and reads again.
def between (inTheWay rivals: Text) (write: Sql.Write Club) (): {Sql Club, Fail, Throw Text} Text :=
  let before := rows inTheWay
  rival rivals
  let answer := told write.save
  "read ${before} in the way; ${answer}; read ${rows inTheWay}"

def inOne (body: () → {Sql Club, Fail, Throw Text} Text): {Sql Club, Fail} Text :=
  match Throw.toResult (() => Sql.transaction body) with
    | Ok answer => answer
    | Err why => why

def emailNine: Text := "select 1 from people where email = 'nine'"

def takeEmail: Text := "insert into people values (9, ''nine'', null) on conflict do nothing"

def setEmail: Sql.Write Club := People.table.set [Sql.to (.email) "nine"] (.id) (Sql.is 1)

def overlap: Text := "select 1 from bookings where room = 1 and id <> 1 and starts < 60 and ends > 50"

def moveBooking: Sql.Write Club := Bookings.table.change { id = 1, room = 1, starts = 50, ends = 60 }

def takeRoom: Text := "insert into bookings values (9, 1, 55, 65) on conflict do nothing"

--| Each run looks for a free address, and a rival takes that one too.
def chased (): {Sql Club, Fail, Throw Text} Text :=
  let count := rows "select 1 from people"
  rival "insert into people values (${count + 100}, ''p${count}'', null)"
  told (People.table.set [Sql.to (.email) "p${count}"] (.id) (Sql.is 1)).save

def tried: (name: Text) → {Sql Club, Fail} Text
  | "set" => inOne (between emailNine takeEmail setEmail)
  | "set-looked" =>
    inOne (between emailNine "begin; select 1 from people where email = ''nine''; ${takeEmail}; commit" setEmail)
  | "set-late" =>
    -- `on conflict` can't be used beside such a constraint. The rival doesn't look first: that would be a 40001.
    inOne
      (between emailNine
          "do $$begin insert into people values (9, ''nine'', null); exception when unique_violation then null; end$$"
          setEmail)
  | "change" => inOne (between emailNine takeEmail (People.table.change { id = 1, email = "nine", team = None }))
  | "insert" => inOne (between emailNine takeEmail (People.table.insert { id = 5, email = "nine", team = None }))
  | "key" =>
    inOne (between "select 1 from people where id = 9" takeEmail (People.table.set [Sql.to (.id) 9] (.id) (Sql.is 1)))
  | "visible" =>
    rival takeEmail
    inOne (between emailNine takeEmail setEmail)
  | "refer-set" =>
    inOne
      (between "select 1 from teams where id = 3" "delete from teams where id = 3"
        (People.table.set [Sql.to (.team) (Some 3)] (.id) (Sql.is 1)))
  | "refer-insert" =>
    inOne
      (between "select 1 from teams where id = 3" "delete from teams where id = 3"
        (People.table.insert { id = 5, email = "five", team = Some 3 }))
  | "referred-delete" =>
    inOne
      (between "select 1 from people where team = 3" "insert into people values (9, ''nine'', 3) on conflict do nothing"
        (Teams.table.delete (.id) (Sql.is 3)))
  | "referred-key" =>
    inOne
      (between "select 1 from people where team = 3" "insert into people values (9, ''nine'', 3) on conflict do nothing"
        (Teams.table.set [Sql.to (.id) 4] (.id) (Sql.is 3)))
  | "exclusion" => inOne (() =>
    if 1 ≤ rows overlap then Throw.throw "refused by the body: the room is taken"
    rival takeRoom
    told moveBooking.save)
  | "exclusion-visible" =>
    rival takeRoom
    inOne (between overlap takeRoom moveBooking)
  | "pair-visible" =>
    inOne
      (between "select 1 from slots where day = 1 and room = 2" "insert into teams values (3) on conflict do nothing"
        (Slots.table.set [Sql.to (.room) 2] (.id) (Sql.is 1)))
  | "chased" => inOne chased
  | "nested" => inOne (() =>
    let before := rows emailNine
    let _ := (Teams.table.insert { id = 7 }).save
    let inner := match Throw.toResult (() => Sql.transaction (between emailNine takeEmail setEmail)) with
      | Ok answer => answer
      | Err why => why
    "outer read ${before}; inner: ${inner}")
  | "weaker" => inOne (() =>
    let _ := rows "set transaction isolation level read committed"
    between emailNine takeEmail setEmail ())
  -- The rest have no transaction of the program's: a trigger lets the rival write, once the update has begun.
  | "alone-set" => told setEmail.save
  | "alone-key" => told (People.table.set [Sql.to (.id) 9] (.id) (Sql.is 1)).save
  | "alone-exclusion" => told moveBooking.save
  | name => Fail.fail "no case ${name}"

--| `one` 300 times over: the last answer and the mean time.
def timed (one: () → {Sql Club, Fail} Text): {Sql Club, Clock, Fail} Text :=
  let start := Clock.elapsed ()
  let answers := (List.range 0 300).map (_ =>
    match Fail.toResult one with
      | Ok said => said
      | Err why => "failed: ${why}")
  let taken := (Clock.elapsed ()).toMicros - start.toMicros
  "${answers.last.getOr ""}; ${taken / 300} microseconds each"

def measured: (name: Text) → {Sql Club, Clock, Fail} Text
  | "timed-exclusion" =>
    rival takeRoom
    timed (() =>
      inOne (() =>
        let _ := rows overlap
        told moveBooking.save))
  | "timed-pair" => timed (() => inOne (() => told (Slots.table.set [Sql.to (.room) 2] (.id) (Sql.is 1)).save))
  | "timed-saved" => timed (() => inOne (() => told (People.table.set [Sql.to (.email) "two"] (.id) (Sql.is 1)).save))
  | name => tried name

def main (): {IO, Fail} () := match (IO.args ()) with
  | [port, name, ..accepted] =>
    let answer := Net.real (() =>
      Entropy.system (() =>
        Clock.real (() =>
          Fail.toResult (() =>
            Sql.overPostgres
              { address = { host = "127.0.0.1", port = port.toNat.getOr 0 }, user = "desk", database = "desk" }
              schema
              (accepted := accepted)
              (tables := [
                Teams.table.described,
                People.table.described,
                Bookings.table.described,
                Slots.table.described
              ])
              (() => measured name)))))
    IO.print
      (match answer with
        | Ok said => "  ${said}"
        | Err why => "  failed: ${why}")
  | _ => Fail.fail "usage: PORT CASE [ACCEPTED ...]"
