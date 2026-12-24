import Sql.Answer (Cells)
import Sql.Mark (Begin, Commit, TakeBack)
import Sql.Value (Null, Words, Whole, Flag)
import Postgres.Status (InTransaction)
import Postgres.Failure (StatementRefused, Lost, OutOfTurn, Conflicts)
import Postgres.Closing (Committed, Again, Unsaved, Unanswered)

--| [`Sql.overPostgres`]: a program's [`Sql`] operations performed on a
--| PostgreSQL server, over one [`Postgres.Connection`] that the handler
--| opens, owns and closes.
--|
--|   import Std (Clock, Fail, IO, Net, Postgres, Sql)
--|
--|   def served (settings: Postgres.Settings) (schema: Sql.Schema) (count: () → {Sql db, Net, Clock, Fail, IO} Nat):
--|       {Net, Clock, IO} () :=
--|     match Fail.toResult (() => Sql.overPostgres settings schema count) with
--|       | Ok rows => IO.print "${rows} rows"
--|       | Err why => IO.print "the database: ${why}"
--|
--| **What is sent.** A `fetch` or a `save` outside a transaction is one
--| statement, or for a write of several steps one transaction; either is
--| sent again when the server takes it back for a conflict with another
--| connection. [`Sql.transaction`] is one serializable transaction, by
--| the rules of [`Postgres.Connection.transaction`]: `BEGIN` travels with
--| its first statement, a body that refuses has its writes taken back and
--| its reads committed, and at a conflict, at a statement or at `COMMIT`,
--| the body runs again from its beginning, up to `tries` times in all.
--| Running again is safe because the body's row is closed: it can ask the
--| database, fail and refuse, and nothing else, so nothing it did outside
--| the database can happen twice. Whatever the program handles between
--| this handler and the transaction (a `State` of its own, say) is, on a
--| run again, as it was when the transaction began.
--|
--| **When the database is broken** the handler fails with `Fail`, itself:
--| the program inside is not resumed, and the connection is closed. That
--| is a server that can't be reached, hangs up or breaks the protocol, a
--| statement it refuses for any reason but a conflict, a conflict on every
--| try, and a `COMMIT` whose answer never came. That last says, in its
--| words, that nobody knows whether the transaction was saved; every other
--| failure inside a transaction saved nothing of it.
--|
--| A program that ends inside a transaction it began with
--| [`Sql.mark`](Sql) and never finished has it taken back, and that is a
--| `Fail` too. [`Sql.transaction`] can't be left that way.
-- docs/proposals/sql-ability.md; docs/reviews/serializable-rerun.md has the rules.

--| A statement as it goes to the server: the text as it is, each value
--| as text with its type left to the server, and null as no value.
def Sql.Statement.query (statement: Sql.Statement): Postgres.Query := {
  text = statement.text,
  values = statement.values.map (match
    | Null => None
    | Words text => Some text
    | Whole number => Some number.toText
    | Flag flag => Some (if flag then "true" else "false"))
}

--| The server's answer as the ability gives it to a read.
def Sql.Answer.ofPostgres (answer: Postgres.Answer): Sql.Answer db :=
  Cells (answer.columns.map (column => (column.name, column.typeNumber))) answer.rows

--| The clash an answer of `rows` rows to the step means, if any.
def Sql.Step.clash (step: Sql.Step) (rows: Nat): Option Sql.Clash := match step.noRow, step.atRows with
  | Some clash, _ if rows == 0 => Some clash
  | _, Some (count, clash) if count ≤ rows => Some clash
  | _, _ => None

--| Where [`Sql.overPostgres`] is in its conversation. `again` is the
--| outermost open transaction from its beginning, given the connection
--| rolled back: what a conflict calls. It is the program's own
--| continuation, kept only from `Begin` to the end of the transaction.
type Sql.Live (again: Type) = {
  connection: Postgres.Connection,
  depth: Nat := 0, -- how many transactions are open, one inside another
  begun: Bool := False, -- whether `BEGIN` has been sent for the outermost
  unsent: List Postgres.Query := [], -- what travels ahead of the next statement
  again: Option again := None
}

--| The conversation with no transaction open.
def Sql.Live.idle (connection: Postgres.Connection): Sql.Live again := { connection }

--| Sends what is waiting and then `queries`, in one write: the answers
--| to `queries`. A statement that ends the transaction it is in is a
--| failure.
def Sql.Live.send (live: Sql.Live again) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Failure, Sql.Live again) :=
  match live.connection.exchange (live.unsent ++ queries) with
    | (Err failure, after) => (Err failure, { live | connection = after, begun = True, unsent = [] })
    | (Ok answers, after) =>
      let now := { live | connection = after, begun = True, unsent = [] }
      if after.status == InTransaction then (Ok (answers.drop live.unsent.length), now)
      else (Err (OutOfTurn "a statement in a transaction ended the transaction itself"), now)

--| Sends a write's steps one at a time inside the open transaction, and
--| stops at the first that clashes: its clash, or `None` when all ran.
def Sql.Live.steps (live: Sql.Live again):
    (steps: List Sql.Step) → {Net, Clock} (Result (Option Sql.Clash) Postgres.Failure, Sql.Live again)
  | [] => (Ok None, live)
  | [step, ..rest] =>
    match live.send [step.statement.query] with
      | (Err failure, after) => (Err failure, after)
      | (Ok answers, after) =>
        match step.clash ((answers.last.map (.rows.length)).getOr 0) with
          | Some clash => (Ok (Some clash), after)
          | None => after.steps rest

--| What a failure inside a transaction says, the connection being
--| rolled back or lost: nothing of the transaction was saved.
def Sql.Live.unsaved (failure: Postgres.Failure): Text :=
  "the database failed inside a transaction, and nothing of it was saved: ${failure.describe}"

--| What a `COMMIT` with no answer says.
def Sql.Live.nobodyKnows (why: Postgres.Lost): Text :=
  "the connection was lost while committing, and nobody knows whether the transaction was saved: ${why.describe}"

--| One statement outside a transaction, sent again at a conflict, with
--| `left` tries left of `tries`.
def Sql.Live.lone (query: Postgres.Query) (tries: Nat) (connection: Postgres.Connection):
    (left: Nat) → {Net, Clock} (Result Postgres.Answer Text, Postgres.Connection)
  | Zero => (Err "the statement met a conflict on each of its ${tries} tries, and nothing was saved", connection)
  | Succ left =>
    match connection.ask query with
      | (Ok answer, after) => (Ok answer, after)
      | (Err (Lost why), after) => (
        Err
          "the connection was lost under a statement, and if it was a write nobody knows whether it was saved: ${why.describe}",
        after
      )
      | (Err failure, after) =>
        if failure.isConflict then Sql.Live.lone query tries after left
        else (Err "the database refused a statement: ${failure.describe}", after)

--| A write of several steps outside a transaction, as a transaction of
--| its own that runs again at a conflict. A clash takes back the steps
--| before it and commits what was read, as a refusal does.
def Sql.Live.together (steps: List Sql.Step) (tries: Nat) (connection: Postgres.Connection):
    (left: Nat) → {Net, Clock} (Result (Result () Sql.Clash) Text, Postgres.Connection)
  | Zero => (Err (Postgres.Failure.describe (Conflicts tries)), connection)
  | Succ left =>
    let opened: Sql.Live () := { connection, depth = 1, unsent = Postgres.Connection.opening }
    match opened.steps steps with
      | (Err failure, after) =>
        if failure.isConflict then Sql.Live.together steps tries after.connection.rolledBack left
        else (Err (Sql.Live.unsaved failure), after.connection.rolledBack)
      | (Ok clash, after) =>
        let ending := if clash.isSome then Postgres.Connection.declining else Postgres.Connection.saving
        let result: Result () Sql.Clash := match clash with
          | Some refusal => Err refusal
          | None => Ok ()
        match after.connection.closing ending with
          | (Committed, closed) => (Ok result, closed)
          | (Again, closed) => Sql.Live.together steps tries closed left
          | (Unsaved why, closed) => (Err (Sql.Live.unsaved why), closed)
          | (Unanswered why, closed) =>
            (Err (if clash.isSome then Sql.Live.unsaved (Lost why) else Sql.Live.nobodyKnows why), closed)

--| A write outside a transaction: nothing for no steps, one statement
--| for one, a transaction for more.
def Sql.Live.written (steps: List Sql.Step) (tries: Nat) (connection: Postgres.Connection):
    {Net, Clock} (Result (Result () Sql.Clash) Text, Postgres.Connection) :=
  match steps with
    | [] => (Ok (Ok ()), connection)
    | [step] =>
      (match Sql.Live.lone step.statement.query tries connection tries with
        | (Err why, after) => (Err why, after)
        | (Ok answer, after) =>
          (match step.clash answer.rows.length with
            | Some clash => (Ok (Err clash), after)
            | None => (Ok (Ok ()), after)))
    | _ => Sql.Live.together steps tries connection tries

--| Ends the handler: the connection is rolled back and closed, and the
--| failure is the handler's own.
def Sql.Live.fail (connection: Postgres.Connection) (why: Text): {Net, Clock, Fail | e} a :=
  let _ := connection.rolledBack.close
  Fail.fail why

--| What a failure at a statement inside a transaction does: a conflict
--| runs the outermost transaction again; anything else ends the handler.
def Sql.Live.stopped (live: Sql.Live (Postgres.Connection → {Net, Clock, Fail | e} a)) (failure: Postgres.Failure):
    {Net, Clock, Fail | e} a :=
  match live.again with
    | Some again if failure.isConflict => again live.connection.rolledBack
    | _ => Sql.Live.fail live.connection (Sql.Live.unsaved failure)

--| The outermost transaction from its beginning, with `left` tries left
--| of `tries`: `resume` is the program from just after `Begin`. Nothing is
--| sent yet: `BEGIN` waits for the first statement.
def Sql.Live.beginning
    (resume: ()
      → {Net, Clock, Fail | e} (Sql.Live (Postgres.Connection → {Net, Clock, Fail | e} a) → {Net, Clock, Fail | e} a))
    (tries: Nat):
    (left: Nat) → (connection: Postgres.Connection) → {Net, Clock, Fail | e} a
  | Zero, connection => Sql.Live.fail connection (Postgres.Failure.describe (Conflicts tries))
  | Succ left, connection => resume () {
    connection,
    depth = 1,
    unsent = Postgres.Connection.opening,
    again = Some (Sql.Live.beginning resume tries left)
  }

--| The write's refusal known before anything is sent, if it has one.
-- SW-8005 gives `Sql.Write` this as a field; until it is merged nothing says so here.
def Sql.Write.refusedUnsent (write: Sql.Write db): Option Sql.Clash := None

--| Runs `prog` with its [`Sql`] operations performed on the PostgreSQL
--| server of `settings`, over one connection, closed when `prog` ends,
--| fails, or the database does. `tries` is how many times in all a
--| transaction, or a statement outside one, is sent before a conflict on
--| each ends the handler.
--|
--| The handler fails, with `Fail`, when the server can't be reached or
--| the database breaks under the program; see the top of this file for
--| what is sent, and what each failure says of what was saved.
def Sql.overPostgres (settings: Postgres.Settings) (schema: Sql.Schema)
    (tries: Nat := 3) (prog: () → {Sql db, Net, Clock, Fail | e} a):
    {Net, Clock, Fail | e} a :=
  match Postgres.connect settings with
    | Err failure => Fail.fail "can't reach the database: ${failure.describe}"
    | Ok connection =>
      -- SW-8008: the live database is compared with `schema` here, and a difference is a Fail.
      let run: Sql.Live (Postgres.Connection → {Net, Clock, Fail | e} a) → {Net, Clock, Fail | e} a :=
        handle Fail.toResult prog with
          | return outcome => live =>
            if 0 < live.depth then
              Sql.Live.fail live.connection "the program ended inside a transaction, which was taken back"
            else
              let _ := live.connection.close
              match outcome with
                | Ok value => value
                | Err why => Fail.fail why
          | Sql.ask statement, resume => live =>
            if 0 < live.depth then
              (match live.send [statement.query] with
                | (Ok [answer], after) => resume (Sql.Answer.ofPostgres answer) after
                | (Ok _, after) => Sql.Live.fail after.connection "one statement was not given one answer"
                | (Err failure, after) => Sql.Live.stopped after failure)
            else
              (match Sql.Live.lone statement.query tries live.connection tries with
                | (Ok answer, after) => resume (Sql.Answer.ofPostgres answer) (Sql.Live.idle after)
                | (Err why, after) => Sql.Live.fail after why)
          | Sql.write write, resume => live =>
            match write.refusedUnsent with
              | Some clash => resume (Err clash) live
              | None =>
                if 0 < live.depth then
                  -- A clash at a later step takes back the steps before it, to a savepoint that
                  -- travels with the first; a write of one step has nothing to take back.
                  let guarded := 1 < write.steps.length
                  let ready :=
                    if guarded then { live | unsent = live.unsent ++ [Postgres.Query.plain "SAVEPOINT write"] }
                    else live
                  (match ready.steps write.steps with
                    | (Err failure, after) => Sql.Live.stopped after failure
                    | (Ok None, after) =>
                      resume
                        (Ok ())
                        (if guarded then
                           { after | unsent = after.unsent ++ [Postgres.Query.plain "RELEASE SAVEPOINT write"] }
                         else after)
                    | (Ok (Some clash), after) =>
                      resume
                        (Err clash)
                        (if guarded then
                           { after |
                             unsent = after.unsent
                               ++ [
                                 Postgres.Query.plain "ROLLBACK TO SAVEPOINT write",
                                 Postgres.Query.plain "RELEASE SAVEPOINT write"
                               ]
                           }
                         else after))
                else
                  (match Sql.Live.written write.steps tries live.connection with
                    | (Ok result, after) => resume result (Sql.Live.idle after)
                    | (Err why, after) => Sql.Live.fail after why)
          | Sql.mark mark, resume => live =>
            match mark with
              | Begin =>
                if live.depth == 0 then
                  (match live.connection.look 10 with
                    | (Err failure, after) => Sql.Live.fail after "the database: ${failure.describe}"
                    | (Ok _, after) => Sql.Live.beginning resume tries tries after)
                else
                  resume () { live |
                    depth = live.depth + 1,
                    unsent = live.unsent ++ [Postgres.Query.plain "SAVEPOINT nested"]
                  }
              | Commit =>
                if live.depth == 0 then Sql.Live.fail live.connection "a transaction was committed that was never begun"
                else if 1 < live.depth then
                  resume () { live |
                    depth = live.depth - 1,
                    unsent = live.unsent ++ [Postgres.Query.plain "RELEASE SAVEPOINT nested"]
                  }
                else if !live.begun then resume () (Sql.Live.idle live.connection)
                else
                  (match live.connection.closing (live.unsent ++ Postgres.Connection.saving) with
                    | (Committed, after) => resume () (Sql.Live.idle after)
                    | (Again, after) =>
                      (match live.again with
                        | Some again => again after
                        | None => Sql.Live.fail after "a conflict, and no transaction to run again")
                    | (Unsaved why, after) => Sql.Live.fail after (Sql.Live.unsaved why)
                    | (Unanswered why, after) => Sql.Live.fail after (Sql.Live.nobodyKnows why))
              | TakeBack =>
                if live.depth == 0 then
                  Sql.Live.fail live.connection "a transaction was taken back that was never begun"
                else if 1 < live.depth then
                  resume () { live |
                    depth = live.depth - 1,
                    unsent = live.unsent
                      ++ [
                        Postgres.Query.plain "ROLLBACK TO SAVEPOINT nested",
                        Postgres.Query.plain "RELEASE SAVEPOINT nested"
                      ]
                  }
                else if !live.begun then resume () (Sql.Live.idle live.connection)
                else
                  (match live.connection.closing Postgres.Connection.declining with
                    | (Committed, after) => resume () (Sql.Live.idle after)
                    | (Again, after) =>
                      (match live.again with
                        | Some again => again after
                        | None => Sql.Live.fail after "a conflict, and no transaction to run again")
                    | (Unsaved why, after) => Sql.Live.fail after (Sql.Live.unsaved why)
                    | (Unanswered why, after) => Sql.Live.fail after (Sql.Live.unsaved (Lost why)))
      run (Sql.Live.idle connection)
