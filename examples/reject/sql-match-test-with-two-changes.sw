-- expect-error: E-TYPE-MISMATCH
-- As sql-match-changed-test.sw, where two parts of the test have changed since,
-- one of them round what is read. The goal's own test is named where the arms use
-- the `match`'s equation too, and what it reads as the `match` has it, not as the
-- program computes to it (SW-8856). `kept` is on the test that is made.
import Std (Fail, Int, List, Nat, Sql, Text, Throw)

@[sql]
type Held = { id: Nat, shelf: Nat, pieces: Nat }

type House = { held: List Held }

def Helds.table: Sql.Table House Held := Sql.table .held (key := .id)

def heldOn (shelf: Nat): Sql.One House Int :=
  Helds.table.all |> .whereIs .shelf shelf |> .total (Sql.the .pieces).sumOrZero

def put (shelf pieces most: Nat): {Sql House, Fail, Throw Text} () :=
  if (heldOn shelf).fetch + pieces.toInt + 1 > most.toInt - 1 then Throw.throw "the shelf is full" else ()

theorem usesNothing ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way)
    (shelf pieces most: Nat) (rest: () → {Sql House, Fail, Throw Text} Text) (before: rule start):
    Sql.Within rule (left _ => rule left) closed start now way (() =>
      put shelf pieces most
      rest ()) :=
  match (heldOn shelf).value now + pieces.toInt > most.toInt with
    | True => before
    | False => before

theorem usesTheEquation ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way)
    (shelf pieces most: Nat) (rest: () → {Sql House, Fail, Throw Text} Text) (before: rule start)
    (goesOn: ∀ (held: Int) => (held > most.toInt) = False
      → Sql.Within rule (left _ => rule left) closed start now way.asked rest):
    Sql.Within rule (left _ => rule left) closed start now way (() =>
      put shelf pieces most
      rest ()) :=
  match full: (heldOn shelf).value now + pieces.toInt > most.toInt with
    | True => (_ => before) full
    | False => goesOn _ full

theorem kept ∀ [rule: House → Prop] (closed: Sql.Closed) (start now: House) (way: Sql.Way) (shelf pieces most: Nat)
    (rest: () → {Sql House, Fail, Throw Text} Text) (before: rule start)
    (goesOn: Sql.Within rule (left _ => rule left) closed start now way.asked rest):
    Sql.Within rule (left _ => rule left) closed start now way (() =>
      put shelf pieces most
      rest ()) :=
  match (heldOn shelf).value now + pieces.toInt + 1 > most.toInt - 1 with
    | True => before
    | False => goesOn
