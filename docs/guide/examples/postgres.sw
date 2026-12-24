-- Chapter 8: a transaction on a PostgreSQL connection, as a function that asks the database and may refuse.
import Std (Clock, Net, Postgres, Throw)
import Std.Postgres.Ended (Saved, Declined, NotSaved, NobodyKnows)

def lastSeat (who: Text) (): {Postgres.Asking, Throw Text} Nat :=
  let taken := (Postgres.Asking.ask { text = "select who from seats" }).rows.length
  if 1 ≤ taken then Throw.throw "no seats left"
  let _ := Postgres.Asking.ask { text = "insert into seats (who) values ($1)", values = [Some who] }
  taken + 1

def book (connection: Postgres.Connection): {Net, Clock} Text :=
  match (connection.transaction (tries := 3) (lastSeat "ada")).fst with
    | Saved seat => "seat ${seat}"
    | Declined why => why
    | NotSaved why => "not booked: ${why.describe}"
    | NobodyKnows _ => "nobody knows whether the seat was booked"
