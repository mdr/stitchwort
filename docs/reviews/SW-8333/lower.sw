-- What `Postgres.Connection.transaction` answers when the row in a
-- write's way is one its transaction can't see (lower.sh):
--
--   stitchwort run lower.sw -- PORT CASE
--
-- Each case looks, lets a rival write, and then writes. The rival is
-- another connection, which the server itself makes in the statement
-- `select rival('…')`: what it did is saved before the next statement,
-- and never seen by the transaction it is in.
import Std (Clock, Entropy, IO, List, Nat, Net, Option, Postgres, Text, Throw)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)

def rows (text: Text): {Postgres.Asking} Nat := (Postgres.Asking.ask (Postgres.Query.plain text)).rows.length

--| Refuses if `inTheWay` gives a row; else lets the rival write, and writes.
def between (inTheWay rivals write: Text) (): {Postgres.Asking, Throw Text} Text :=
  if 0 < rows inTheWay then Throw.throw "refused by the body: taken"
  let _ := rows "select rival('${rivals}')"
  let _ := rows write
  "saved"

def emailNine: Text := "select 1 from people where email = 'nine'"

def takeEmail: Text := "insert into people values (9, ''nine'') on conflict do nothing"

def setEmail: Text := "update people set email = 'nine' where id = 1"

def insertEmail: Text := "insert into people values (5, 'nine')"

--| The rival looks for the address before it takes it.
def takeLooking: Text := "begin; select 1 from people where email = ''nine''; ${takeEmail}; commit"

def overlap: Text := "select 1 from bookings where id <> 1 and starts < 60 and ends > 50"

def takeRoom: Text := "insert into bookings values (9, 55, 65) on conflict do nothing"

--| `on conflict` can't be used beside a constraint checked at `COMMIT`.
def takeLate: Text :=
  "do $$begin insert into people values (9, ''nine''); exception when unique_violation then null; end$$"

def tried: (name: Text) → {Postgres.Asking, Throw Text} Text
  | "set" => between emailNine takeEmail setEmail ()
  | "set-looked" => between emailNine takeLooking setEmail ()
  | "insert" => between emailNine takeEmail insertEmail ()
  | "insert-unlooked" => between "select 1 where false" takeEmail insertEmail ()
  | "exclusion" => between overlap takeRoom "update bookings set starts = 50, ends = 60 where id = 1" ()
  | "set-late" => between emailNine takeLate setEmail ()
  | "stays" =>
    between "select 1 where false" "delete from people where id = 77" "insert into people values (5, 'one')" ()
  | other => Throw.throw "no case ${other}"

def main (): {IO} () := Net.real (() =>
  Entropy.system (() =>
    Clock.real (() =>
      match IO.args () with
        | [port, name] =>
          let settings: Postgres.Settings :=
            { address = { host = "127.0.0.1", port = port.toNat.getOr 5432 }, user = "desk", database = "desk" }
          (match Postgres.connect settings with
            | Err why => IO.print "can't connect: ${why.describe}"
            | Ok connection =>
              let (ended, after) := connection.transaction (tries := 10) (() => tried name)
              let _ := after.close
              IO.print
                (match ended with
                  | Saved said => "  ${said}"
                  | Declined why => "  ${why}"
                  | NotSaved why => "  not saved: ${why.describe}"
                  | NobodyKnows why => "  nobody knows: ${why.describe}"))
        | _ => IO.print "usage: stitchwort run lower.sw -- PORT CASE")))
