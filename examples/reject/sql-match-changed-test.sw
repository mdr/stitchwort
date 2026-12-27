-- expect-error: E-TYPE-MISMATCH
-- The program's test was changed after this was proved: one piece is kept
-- back now. The `match` on the old test gets a note that says which test the
-- program makes there, also where the test reads the database.
import Std (Fail, Int, List, Nat, Sql, Text, Throw)

@[sql]
type Held = { id: Nat, shelf: Nat, pieces: Nat }

type House = { held: List Held }

def Helds.table: Sql.Table House Held := Sql.table .held (key := .id)

def heldOn (shelf: Nat): Sql.One House Int :=
  Helds.table.all |> .whereIs .shelf shelf |> .total (Sql.the .pieces).sumOrZero

def put (shelf pieces most: Nat): {Sql House, Fail, Throw Text} () :=
  if (heldOn shelf).fetch + pieces.toInt > most.toInt - 1 then Throw.throw "the shelf is full" else ()

theorem putThen ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way) (shelf pieces most: Nat)
    (rest: () → {Sql House, Fail, Throw Text} Text) (before: rule start)
    (goesOn: Sql.Within rule (left _ => rule left) closed start now way.asked rest):
    Sql.Within rule (left _ => rule left) closed start now way (() =>
      put shelf pieces most
      rest ()) :=
  match full: (heldOn shelf).value now + pieces.toInt > most.toInt with
    | True => before
    | False => goesOn
