-- docs/proposals/sql-ability.md, choice 1: the database's type as the
-- ability's parameter, and a program with two databases. A row has each
-- ability once, so no function performs both; one is handled where the
-- other is still open. (What is refused: mistakes.sw.txt.)
--
--   $ stitchwort test two-databases.sw
import Std (Fail, State)

type Q (db: Type) (row: Type) = { rows: db → List row }

ability Db (db: Type) where
  ask: Nat → {Db db} db

def Db.rows (query: Q db row): {Db db} List row := query.rows (Db.ask 0)

def Db.onModel (start: db) (prog: () → {Db db | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Db.ask n, resume => resume start

type Depot = { parcels: List Nat }
type Ledger = { lines: List Text }

def parcels: Q Depot Nat := { rows = .parcels }
def lines: Q Ledger Text := { rows = .lines }

-- Two databases: a row has each ability once, so no function performs both. One is
-- handled where the other is still open.
def ledgerLines(): {Db Ledger} List Text := Db.rows lines

def both (ledger: Ledger): {Db Depot} (List Nat, List Text) :=
  let mine := Db.rows parcels
  (mine, Db.onModel ledger ledgerLines)

test "two databases, one handled inside the other" :=
  Db.onModel ({ parcels = [1] }: Depot) (() => both { lines = ["a"] }) == ([1], ["a"])
