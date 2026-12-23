-- Experiment for postgres.md, §5 and §6: the `Sql` ability, a transaction as
-- a scope, and a fake to run both on. Pg/Statement.sw has the statement type
-- that data can't get into, Parcels.sw is the application, and refused.sw is
-- what the types turn away. The namespace is `Pg` only so that the ability
-- can be `Sql`; in std both would sit in `Std.Sql`.
namespace Pg

import Pg.Statement (Record, Row, Statement, Value)
import Std (Empty, List, Option, Result, State, Text)

-- The ability

--| What the server said was wrong: the five-character SQLSTATE and the
--| message.
type Error = { code: Text, message: Text }

type Step = | Begin | Commit | Rollback

ability Sql where
  --| Runs one statement and gives its rows.
  execute: Statement → {Sql} Result (List Row) Error
  --| Marks a transaction's edges. `Sql.transaction` is the way to call it.
  step: Step → {Sql} Result () Error

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

--| Runs a statement and reads each row as an `a`; an error from the server,
--| or a row that doesn't fit `a`, is thrown.
def Sql.query [auto record: Record a] (statement: Statement): {Sql, Throw Error} List a :=
  match Sql.execute statement with
    | Err error => throw error
    | Ok rows => rows.map (row =>
      match record.read row with
        | Ok item => item
        | Err why => throw { code = "row", message = why })

--| One transaction around `work`: committed when `work` returns, rolled
--| back when it throws, and the error thrown on. Work that is dropped (a
--| request stopped at its time limit) reaches neither, and the handler rolls
--| it back before the connection is used again.
def Sql.transaction (work: () → {Sql, Throw Error | e} a): {Sql, Throw Error | e} a :=
  let _ := Sql.step Begin
  let outcome :=
    handle work() with
      | return result => Ok result
      | Throw.raise error, _ => Err error
  match outcome with
    | Err error =>
      let _ := Sql.step Rollback
      throw error
    | Ok result =>
      match Sql.step Commit with
        | Ok _ => result
        | Err error => throw error

-- The fake

--| A fake server's state: what is committed, and inside a transaction the
--| copy its statements work on (`failed` once one of them was refused).
type Fake (table: Type) = {
  committed: table,
  working: Option table,
  failed: Bool,
  sent: List Text
}

def Fake.start (table: t): Fake t := { committed = table, working = None, failed = False, sent = [] }

--| A fake database: `answer` says what a statement's text and values do to a
--| table of the test's own making. It knows no SQL; what it gives the code
--| under test is the protocol's behaviour around statements: values apart
--| from text, a transaction's copy, a failed transaction refusing everything
--| until it ends, a commit of a failed one rolling back, and a transaction
--| left open by dropped work thrown away at the next `Begin`.
def Sql.fake [t: Type]
    (answer: (Text, List Value) → t → Result (List Row, t) Error) (prog: () → {Sql, State (Fake t) | e} a):
    {State (Fake t) | e} a :=
  handle prog() with
    | return result => result
    | Sql.step edge, resume =>
      let db := State.get ()
      match edge with
        | Begin =>
          State.put { db | working = Some db.committed, failed = False }
          resume (Ok ())
        | Rollback =>
          State.put { db | working = None, failed = False }
          resume (Ok ())
        | Commit =>
          State.put { db |
            committed = if db.failed then db.committed else db.working.getOr db.committed,
            working = None,
            failed = False
          }
          resume
            (if db.failed then Err { code = "25P02", message = "the transaction had failed, so it was rolled back" }
             else Ok ())
    | Sql.execute statement, resume =>
      let db := State.get ()
      let logged := { db | sent = db.sent ++ [statement.text] }
      if db.failed then
        State.put logged
        resume (Err { code = "25P02", message = "current transaction is aborted" })
      else
        match answer (statement.text, statement.parameters) (db.working.getOr db.committed) with
          | Err error =>
            State.put { logged | failed = db.working.isSome }
            resume (Err error)
          | Ok (rows, after) =>
            State.put (if db.working.isSome then { logged | working = Some after } else { logged | committed = after })
            resume (Ok rows)
