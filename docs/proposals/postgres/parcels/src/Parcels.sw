-- Experiment for postgres.md: the parcels service's storage (layered.sw's
-- `Parcels` ability) as statements, run on Pg.sw's fake.
namespace Parcels

import Pg (Error, Fake, Sql, Throw, throw)
import Pg.Statement (Record, Row, Statement, Value, Written, natColumn, textColumn, toValue)
import Std (List, Nat, Option, Result, State, Text)

type ParcelId = new Nat

type Parcel = { owner: Text, postcode: Text, grams: Nat, pence: Nat }

-- @[row]: the instance below is what the mark would generate
instance Parcel.row: Record Parcel := {
  columns = ["owner", "postcode", "grams", "pence"],
  read = row =>
    match row with
      | [first, second, third, fourth] =>
        let owner <- textColumn.read first
        let postcode <- textColumn.read second
        let grams <- natColumn.read third
        let pence <- natColumn.read fourth
        Ok { owner, postcode, grams, pence }
      | _ => Err "a parcel has 4 columns, not ${row.length}"
}

-- @[row]
type Inserted = { id: Nat }

instance Inserted.row: Record Inserted := {
  columns = ["id"],
  read = match
    | [only] => (natColumn.read only).map (id => { id })
    | _ => Err "expected the new row's id"
}

ability Parcels where
  insert: Parcel → {Parcels} ParcelId
  find: ParcelId → {Parcels} Option Parcel

-- With the literal form these read
--   "insert into parcels (${columns Parcel}) values (${parcel.owner}, …) returning id"
--   "select ${columns Parcel} from parcels where id = ${id.value}"

def insertParcel (parcel: Parcel): Statement :=
  Statement.template
    ["insert into parcels (owner, postcode, grams, pence) values (", ", ", ", ", ", ", ") returning id"]
    [toValue parcel.owner, toValue parcel.postcode, toValue parcel.grams, toValue parcel.pence]

def findParcel (id: ParcelId): Statement :=
  (Statement.template ["select "] []).append (Statement.columns Parcel)
    |> .append (Statement.template [" from parcels where id = ", ""] [toValue id.value])

--| The parcel table in a database: each operation is one statement.
def inSql (prog: () → {Parcels, Sql, Throw Error | e} a): {Sql, Throw Error | e} a :=
  handle prog() with
    | return result => result
    | Parcels.insert parcel, resume =>
      match Sql.query (insertParcel parcel) with
        | [inserted, .._] => resume (ParcelId (inserted: Inserted).id)
        | [] => throw { code = "row", message = "the insert returned no id" }
    | Parcels.find id, resume => resume (Sql.query (findParcel id)).head

-- The fake's table, and what the two statements do to it

type Table = List Parcel

def answer (sent: (Text, List Value)) (table: Table): Result (List Row, Table) Error := match sent with
  | ("insert into parcels" ++ _, [Written owner, Written postcode, Written grams, Written pence]) =>
    if postcode == "NOWHERE" then Err { code = "23514", message = "new row violates check constraint" }
    else
      Ok (
        [[Written "${table.length}"]],
        table ++ [{ owner, postcode, grams = grams.toNat.getOr 0, pence = pence.toNat.getOr 0 }]
      )
  | ("select owner, postcode, grams, pence from parcels where id = $1", [Written id]) => Ok (
    ((id.toNat.getOr 0 |> table.get).map (parcel =>
      [Written parcel.owner, Written parcel.postcode, Written "${parcel.grams}", Written "${parcel.pence}"])).toList,
    table
  )
  | (text, _) => Err { code = "42601", message = "the fake doesn't know: ${text}" }

--| Runs storage code on the fake, giving the fake's final state and the
--| result, or the error thrown.
def onFake (prog: () → {Parcels, Sql, Throw Error} a): (Fake Table, Result a Error) := State.run (Fake.start []) (() =>
  Sql.fake answer (() =>
    handle inSql prog with
      | return result => Ok result
      | Throw.raise error, _ => Err error))

def tea: Parcel := { owner = "ada", postcode = "EH1 1AA", grams = 1200, pence = 350 }

test "a parcel is stored and found again" := (onFake (() => Parcels.find (Parcels.insert tea))).snd == Ok (Some tea)

test "the statement's text is the same whatever the values are" :=
  let hostile := { tea | postcode = "'); drop table parcels; --" }
  let (db, found) := onFake (() => Parcels.find (Parcels.insert hostile))
  found == Ok (Some hostile)
    ∧ db.sent
      == ["insert into parcels (owner, postcode, grams, pence) values ($1, $2, $3, $4) returning id",
        "select owner, postcode, grams, pence from parcels where id = $1"]

test "a transaction that returns is committed" :=
  let (db, _) := onFake (() => Sql.transaction (() => Parcels.insert tea))
  db.committed == [tea] ∧ db.working == None

test "a throw inside a transaction rolls both rows back" :=
  let (db, result) := onFake (() =>
    Sql.transaction (() =>
      let _ := Parcels.insert tea
      let _ := Parcels.insert { tea | postcode = "NOWHERE" }
      ()))
  db.committed == [] ∧ result == Err { code = "23514", message = "new row violates check constraint" }

--| A request stopped from outside: whoever handles this never resumes.
ability Deadline where
  pass: () → {Deadline} ()

test "work dropped mid-transaction commits nothing, and the next transaction starts clean" :=
  let (db, _) := onFake (() =>
    let dropped :=
      handle Sql.transaction (() => (let _ := Parcels.insert tea; Deadline.pass (); 1)) with
        | return count => count
        | Deadline.pass _, _ => 0
    Sql.transaction (() => Parcels.insert { tea | owner = "grace" }))
  db.committed == [{ tea | owner = "grace" }]
