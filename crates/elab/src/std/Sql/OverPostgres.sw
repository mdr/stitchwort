import Sql.Answer (Cells)
import Sql.Clash (Taken)
import Postgres.Verdict (Conflict, Clash, Stays)
import Sql.Value (Flag)
import Sql.Mark (Begin, Commit, TakeBack, Spoil, Unmeant)
import Postgres.Status (InTransaction)
import Postgres.Failure (Lost, OutOfTurn, StatementRefused)
import Postgres.Closing (Committed, Again, Unsaved, Unanswered)

--| [`Sql.overPostgres`]: a program's [`Sql`] operations performed on a
--| PostgreSQL server, over one [`Postgres.Connection`] that the handler
--| opens, owns and closes.
--|
--|   import Std (Clock, Entropy, Fail, IO, List, Nat, Net, Postgres, Sql)
--|
--|   def served (settings: Postgres.Settings) (schema: Sql.Schema) (tables: List Sql.Described)
--|       (count: () → {Sql db, Net, Clock, Fail, IO} Nat): {Net, Clock, Entropy, IO} () :=
--|     match Fail.toResult (() => Sql.overPostgres settings schema (tables := tables) count) with
--|       | Ok rows => IO.print "${rows} rows"
--|       | Err why => IO.print "the database: ${why}"
--|
--| **What is sent.** A `fetch` or a `save` outside a transaction is one
--| statement, or for a write of several steps one transaction. An add
--| ([`Sql.Add.save`]) is always a transaction: what goes before its
--| insert, the insert, whose returned row is the number, and then what
--| uses the number, unless that is known to be refused once the number
--| is read; a refusal anywhere takes back all of it. Each of these is
--| sent again when the server takes it back for a conflict with another
--| connection. An insert that gave no row is followed by one question more:
--| does a row share one of the keys the table value declares? If not, a
--| rule of the database's that the program doesn't know refused it, and it
--| fails instead of answering `Taken` ([`Sql.Sharing`]).
--| [`Sql.transaction`] is one serializable transaction, by
--| the rules of [`Postgres.Connection.transaction`]: `BEGIN` travels with
--| its first statement, a body that refuses has its writes taken back and
--| its reads committed, and at a conflict, at a statement or at `COMMIT`,
--| the body runs again from its beginning, up to `tries` times in all.
--| So it does when a unique or an exclusion constraint refuses an update:
--| the row in the way may be one the transaction can't see
--| ([`Sql.Live.verdict`]), and the next run sees it.
--| Running again is safe because the body's row is closed: it can ask the
--| database, fail and refuse, and nothing else, so nothing it did outside
--| the database can happen twice (and only `Sql.transaction` can begin
--| one, below). Whatever the program handles between
--| this handler and the transaction (a `State` of its own, say) is, on a
--| run again, as it was when the transaction began.
--|
--| **When the database is broken** the operation that met it fails, with
--| `Fail`, where the program asked: `fetch`, `save` and
--| [`Sql.transaction`] each can. So a request of a service fails (under
--| [`Http.serveWith`], a 500) and the service goes on. That is a server
--| that can't be reached, hangs up or breaks the protocol, a statement it
--| refuses for any reason but those above, and tries that ran out. A read
--| whose answer the program can't read is one more ([`Sql.unreadable`]).
--| In a transaction, whichever it was, nothing more is sent and the whole
--| of it fails, even if the body catches the failure and goes on. The
--| failure of a transaction says nothing of it was saved, with one
--| exception: when the connection is lost after `COMMIT` was sent and
--| before its answer, it says that nobody knows, and so does a write
--| outside a transaction that loses the connection.
--|
--| **Connecting again.** A lost connection is replaced at the next
--| operation: one attempt, within the settings' limits, with no waiting
--| and no loop, so with the database down each operation fails as soon as
--| the connection is refused, or after `connectWithin` twice over
--| (connecting, then signing in) and `replyWithin` twice over (the two
--| answers of the check below) at worst. What had not reached the server,
--| or can't have been saved, is then sent again by the handler itself,
--| three times in all at most, within `tries`: a statement on a
--| connection found closed before anything was sent, a read outside a
--| transaction, and a transaction whose `COMMIT` had not been sent (the
--| server rolled it back), from its beginning. Never a `COMMIT` whose answer was lost, nor a write outside
--| a transaction that may have been received.
--|
--| **Every connection is checked** before it is used, the first and each
--| one made again: `show transaction_isolation` must answer
--| `serializable`, `show timezone` `UTC` and `show datestyle` a style that
--| starts with `ISO`, which the connection asked for when it began, and
--| [`Sql.verify`] must find the live tables to be the
--| schema's, but for stops listed in `accepted`. A connection that fails
--| the check is closed, and what asked for it fails; nothing is
--| remembered, so the next operation looks again, and a database put
--| right is found right without a restart.
--|
--| **The program's tables** can be behind the schema too, when no theorem
--| says that their [`Sql.Table.faults`] are none. Those given as `tables`
--| are compared with it once, at the start, before anything is sent, and
--| a difference stops the handler. The notes name each table of the
--| schema that was not given.
--|
--| Only what is wrong when the handler starts is the handler's own
--| `Fail`: tables that differ from the schema, a server that can't be
--| reached, or one that doesn't pass the check; the program inside is
--| then never run.
--|
--| **Only [`Sql.transaction`] begins a transaction.** A mark needs a
--| [`Sql.Closed`], which a program can't make (it can take one, with a
--| handler of [`Sql`] of its own that keeps what a mark carries), so between a transaction's
--| marks there is only the body `Sql.transaction` was given, and running
--| it again does nothing twice outside the database. Two things are still
--| seen twice on a run again, both the author's own doing: a handler of
--| [`Sql`] written between the program and this one sees the
--| transaction's operations each time it runs, and one that kept a mark
--| it was passed and performed it later would begin a transaction by
--| hand.
-- docs/proposals/sql-ability.md; docs/reviews/serializable-rerun.md has the rules.

--| A statement as it goes to the server: the text as it is, each value
--| as text with its type left to the server, and null as no value.
def Sql.Statement.query (statement: Sql.Statement): Postgres.Query := {
  text = statement.text,
  values = statement.values.map (match
    | Flag flag => Some (if flag then "true" else "false")
    | value => value.sent)
}

--| The server's answer as the ability gives it to a read.
def Sql.Answer.ofPostgres (answer: Postgres.Answer): Sql.Answer db :=
  Cells (answer.columns.map (column => (column.name, column.typeNumber))) answer.rows

--| The clash the server's answer to the step means, if any: by the rows
--| it gave, or for `noChange` by the count of rows changed, which the
--| server's tag ends with (`DELETE 0`).
def Sql.Step.clash (step: Sql.Step) (answer: Postgres.Answer): Option Sql.Clash :=
  match step.noRow, step.atRows, step.noChange with
    | Some clash, _, _ if answer.rows.isEmpty => Some clash
    | _, Some (count, clash), _ if count ≤ answer.rows.length => Some clash
    | _, _, Some clash if answer.changed == Some 0 => Some clash
    | _, _, _ => None

--| Where [`Sql.overPostgres`] is in its conversation. `again` is the
--| outermost open transaction from its beginning, given a connection with
--| nothing open on it: what a conflict or a lost connection calls. It is
--| the program's own continuation, kept only from `Begin` to the end of
--| the transaction.
type Sql.Live (again: Type) = {
  connection: Postgres.Connection, -- perhaps closed: the next operation outside a transaction then connects again
  depth: Nat := 0, -- how many transactions are open, one inside another
  begun: Bool := False, -- whether `BEGIN` has been sent for the outermost
  unsent: List Postgres.Query := [], -- what travels ahead of the next statement
  doubted: Option again := None, -- `again` after what may be a conflict and may stay, or a lost connection; none when that has been tried enough
  again: Option again := None,
  broken: Option Text := None -- why the open transaction can go no further: what its operations answer until it ends
}

--| The conversation with no transaction open.
def Sql.Live.idle (connection: Postgres.Connection): Sql.Live again := { connection }

--| The open transaction, broken: nothing more of it is sent.
def Sql.Live.breaking (live: Sql.Live again) (connection: Postgres.Connection) (why: Text): Sql.Live again :=
  { connection, depth = live.depth, broken = Some why }

--| What is said of a statement that ended the transaction it was in.
def Sql.Live.endedItself: Text := "a statement in a transaction ended the transaction itself"

--| Whether the steps ask if a value is taken before they write it.
def Sql.Live.asksTaken (steps: List Sql.Step): Bool := steps.any (step =>
  match step.atRows with
    | Some (_, Taken _) => True
    | _ => False)

--| The failure's [`Postgres.Verdict`], for a write that perhaps `asked`
--| first if a value was `Taken`. A unique constraint's 23505 is then
--| known to be for a row that the transaction can't see, and so a
--| `Conflict`, where [`Postgres.Failure.verdict`] can only say `Clash`:
--| a write that asks does so about every constraint it could break. Of a
--| table that isn't in `schema` nothing is known.
--|
--| A foreign key needs none of this: the write and its rival each read
--| what the other writes, and PostgreSQL answers that with a conflict.
-- docs/reviews/SW-8278 has the runs.
def Sql.Live.verdict (schema: Sql.Schema) (failure: Postgres.Failure) (asked: Bool): Postgres.Verdict :=
  match failure.verdict, failure with
    | Clash, StatementRefused error =>
      let known := schema.tables.any (table => Some table.name == error.table)
      if error.code == "23505" ∧ asked ∧ known then Conflict else Clash
    | verdict, _ => verdict

--| The longest wait after a conflict in run number `run`, in
--| microseconds: none after the first two, then 2 ms, doubled with each
--| run, and 16 ms at most. With `tries` left at 10 a transaction waits
--| 78 ms in all at most, and half of that on average.
def Sql.Live.longest (run: Nat): Nat := if run < 3 then 0 else Nat.min 16000 (250 * Nat.pow 2 run)

--| Waits before a transaction runs again after a conflict, with `left`
--| of its `tries` left (with none it doesn't): a random time, up to
--| [`Sql.Live.longest`], for which it draws two random bytes. Two copies
--| of a service that meet are best run again at once; where many fight
--| for one row, waiting lets some of them through. Nobody else is served
--| by this copy meanwhile ([`Http.serve`] takes one request at a time),
--| hence so short; when the program is asked to stop a wait ends at once
--| ([`Clock.pause`]).
-- docs/reviews/SW-8329 has the measurements.
def Sql.Live.rest (tries left: Nat): {Clock, Entropy} () :=
  if left == 0 ∨ tries - left < 3 then ()
  else
    let share := match Entropy.bytes 2 with
      | Some drawn => drawn.toNatBigEndian
      | None => 32768
    Clock.pause (Duration.ofMicros (Sql.Live.longest (tries - left) * share / 65536))

--| Sends what is waiting and then `queries`, in one write: the answers
--| to `queries`. A statement that ends the transaction it is in is a
--| failure.
def Sql.Live.send (live: Sql.Live again) (queries: List Postgres.Query):
    {Net, Clock} (Result (List Postgres.Answer) Postgres.Failure, Sql.Live again) :=
  match live.connection.exchange (live.unsent ++ queries) with
    | (Err failure, after) =>
      (Err (Sql.Live.overran after failure), { live | connection = after, begun = True, unsent = [] })
    | (Ok answers, after) =>
      let now := { live | connection = after, begun = True, unsent = [] }
      if after.status == InTransaction then (Ok (answers.drop live.unsent.length), now)
      else (Err (OutOfTurn Sql.Live.endedItself), now)

--| Why an insert that gave no row fails when no row of the table shares a
--| declared key with the new one ([`Sql.Sharing`]). `rules` are the names
--| of the table's unique and exclusion constraints, declared or not.
def Sql.Sharing.hidden (sharing: Sql.Sharing) (rules: List (List (Option Text))): Text :=
  let named := match rules with
    | [[Some names]] => "the unique and exclusion constraints on it are ${names}"
    | _ => "it has no unique or exclusion constraint, so it was a trigger or a rule"
  "a new row of ${sharing.table} was refused by a rule of the database's that the program doesn't declare, for no row there shares a declared key with it (${named}). Declare a unique column with `withUnique`; keep any other rule in a transaction that reads before it writes, and drop it from the database"

--| The names of the unique and exclusion constraints of the table asked
--| about, and of its unique indexes, joined.
def Sql.Sharing.rules (sharing: Sql.Sharing): Postgres.Query := {
  text = "select string_agg(i.relname, ', ' order by i.relname) from pg_index x join pg_class i on i.oid = x.indexrelid where x.indrelid = $1::regclass and (x.indisunique or x.indisexclusion)",
  values = [Some (Sql.name sharing.table)]
}

--| The clash the server's answer to the step means, inside the open
--| transaction. An insert's `Taken` is believed only when a row does
--| share a declared key, which is asked here, of the snapshot the insert
--| was refused in: a row the snapshot can't see would have been a
--| conflict (40001) at the insert, not an answer of no row.
def Sql.Live.judged (live: Sql.Live again) (step: Sql.Step) (answer: Postgres.Answer):
    {Net, Clock} (Result (Option Sql.Clash) Postgres.Failure, Sql.Live again) :=
  match step.clash answer, step.unsure with
    | None, _ => (Ok None, live)
    | Some clash, None => (Ok (Some clash), live)
    | Some clash, Some sharing =>
      match live.send [sharing.statement.query] with
        | (Err failure, after) => (Err failure, after)
        | (Ok [found], after) =>
          if !found.rows.isEmpty then (Ok (Some clash), after)
          else
            (match after.send [sharing.rules] with
              | (Err failure, last) => (Err failure, last)
              | (Ok answers, last) => (Err (OutOfTurn (sharing.hidden (answers.flatMap .rows))), last))
        | (Ok _, after) => (Err (OutOfTurn "one statement was not given one answer"), after)

--| What the program makes of the rows a `judged` step ([`Sql.Step`]) was
--| answered: the clash they refuse the write with, or none.
def Sql.Judge.verdict (judge: Sql.Judge) (answer: Postgres.Answer): Result (Option Sql.Clash) Postgres.Failure :=
  (judge.of (answer.columns.map (column => (column.name, column.typeNumber))) answer.rows).mapError (unread =>
    OutOfTurn "a row that a write would change doesn't read: ${unread.words}")

--| Sends a write's steps one at a time inside the open transaction, and
--| stops at the first that clashes: its clash, or `None` when all ran. Each
--| `judged` step takes the next of `judges`.
def Sql.Live.steps (live: Sql.Live again) (judges: List Sql.Judge):
    (steps: List Sql.Step) → {Net, Clock} (Result (Option Sql.Clash) Postgres.Failure, Sql.Live again)
  | [] => (Ok None, live)
  | [step, ..rest] =>
    match live.send [step.statement.query] with
      | (Err failure, after) => (Err failure, after)
      | (Ok answers, after) =>
        let [answer] := answers else (Err (OutOfTurn "one statement was not given one answer"), after)
        match after.judged step answer with
          | (Ok None, sure) =>
            if !step.judged then sure.steps judges rest
            else
              (match judges with
                | [] => (Err (OutOfTurn "a write asks for rows to judge and doesn't say how"), sure)
                | [judge, ..later] =>
                  match judge.verdict answer with
                    | Ok None => sure.steps later rest
                    | said => (said, sure))
          | other => other

--| A write's steps inside the open transaction: saved so far, or the
--| clash that stopped them.
def Sql.Live.writing (live: Sql.Live again) (steps: List Sql.Step) (judges: List Sql.Judge):
    {Net, Clock} (Result (Result () Sql.Clash) Postgres.Failure, Sql.Live again) :=
  match live.steps judges steps with
    | (Err failure, after) => (Err failure, after)
    | (Ok (Some clash), after) => (Ok (Err clash), after)
    | (Ok None, after) => (Ok (Ok ()), after)

--| The number in the one row an add's insert returned.
def Sql.Add.number (add: Sql.Add db) (answer: Postgres.Answer): Result Nat Postgres.Failure :=
  let heading := answer.columns.map (column => (column.name, column.typeNumber))
  let [values] := answer.rows else Err (OutOfTurn "an insert that returns its number answered more than one row")
  match (Sql.Cell.zip heading values).map add.read with
    | Some (Ok key) => Ok key
    | _ => Err (OutOfTurn "the number the database made for a new row doesn't read")

--| An add inside the open transaction, in the order its parts must go:
--| `before`, the insert (the last of `steps`) with the number read from
--| the row it returns, `unfit` asked of the number, then `rest`. The
--| number, or the clash that stopped it, after which nothing more of it
--| was sent.
def Sql.Live.adding (live: Sql.Live again) (add: Sql.Add db):
    {Net, Clock} (Result (Result Nat Sql.Clash) Postgres.Failure, Sql.Live again) :=
  match add.steps.reverse with
    | [] => (Err (OutOfTurn "an add with no insert to send"), live)
    | [insert, ..earlier] =>
      match live.steps add.judges (add.before ++ earlier.reverse) with
        | (Err failure, after) => (Err failure, after)
        | (Ok (Some clash), after) => (Ok (Err clash), after)
        | (Ok None, ahead) =>
          match ahead.send [insert.statement.query] with
            | (Err failure, after) => (Err failure, after)
            | (Ok answers, after) =>
              match answers.last with
                | None => (Err (OutOfTurn "one statement was not given one answer"), after)
                | Some answer =>
                  match after.judged insert answer with
                    | (Err failure, last) => (Err failure, last)
                    | (Ok (Some clash), last) => (Ok (Err clash), last)
                    | (Ok None, after) =>
                      match add.number answer with
                        | Err failure => (Err failure, after)
                        | Ok key =>
                          match add.unfit key with
                            | Some clash => (Ok (Err clash), after)
                            | None =>
                              match after.steps (add.restJudges key) (add.rest key) with
                                | (Err failure, last) => (Err failure, last)
                                | (Ok (Some clash), last) => (Ok (Err clash), last)
                                | (Ok None, last) => (Ok (Ok key), last)

--| `work` inside the open transaction, under a savepoint of its own, so
--| that a clash takes back what `work` sent before it and leaves the rest
--| of the transaction standing. The savepoint travels with `work`'s
--| first statement, and its release or rollback with the next one.
def Sql.Live.guarded (live: Sql.Live again)
    (work: Sql.Live again → {Net, Clock} (Result (Result v Sql.Clash) Postgres.Failure, Sql.Live again)):
    {Net, Clock} (Result (Result v Sql.Clash) Postgres.Failure, Sql.Live again) :=
  match work { live | unsent = live.unsent ++ [Postgres.Query.plain "SAVEPOINT write"] } with
    | (Err failure, after) => (Err failure, after)
    | (Ok (Ok value), after) =>
      (Ok (Ok value), { after | unsent = after.unsent ++ [Postgres.Query.plain "RELEASE SAVEPOINT write"] })
    | (Ok (Err clash), after) => (
      Ok (Err clash),
      { after |
        unsent = after.unsent
          ++ [Postgres.Query.plain "ROLLBACK TO SAVEPOINT write", Postgres.Query.plain "RELEASE SAVEPOINT write"]
      }
    )

--| What a failure inside a transaction says, the connection being
--| rolled back or lost: nothing of the transaction was saved.
def Sql.Live.unsaved: (failure: Postgres.Failure) → Text
  -- Such a statement may have been a `COMMIT` of the author's own writing.
  | OutOfTurn what if what == Sql.Live.endedItself => "${what}; what of it was saved is not known"
  | failure => "the database failed inside a transaction, and nothing of it was saved: ${failure.describe}"

--| What the rest of a transaction is answered after a read in it whose
--| answer the program couldn't read.
def Sql.Live.spoiled (why: Text): Text := "nothing of the transaction was saved: ${why}"

--| What a `COMMIT` with no answer says.
def Sql.Live.nobodyKnows (why: Postgres.Lost): Text :=
  "the connection was lost while committing, and nobody knows whether the transaction was saved: ${why.describe}"

--| What running out of tries says.
def Sql.Live.triedOut (what: Text) (tries: Nat): Text :=
  "${what} was tried ${tries} times and met a conflict or lost the connection each time; nothing of it was saved (`Sql.overPostgres` takes `(tries := n)` for more)"

--| What [`Sql.overPostgres`] connects with: where, what the database
--| must be, and which differences from it the author has accepted. `tell`
--| is a function from the notes of a later connection that were not among
--| `told`, the first one's.
type Sql.Door (tell: Type) = {
  settings: Postgres.Settings,
  schema: Sql.Schema,
  accepted: List Text,
  told: List Text,
  tell: tell,
  statementWithin: Duration, -- zero sets no limit
  declared: List (Text, Text) := [], -- the rules of the program's tables, each a table and a name
  spelled: List (Text, Text, List Text) := [] -- the words of their columns' types: a table, a column, its words
}

--| What a new connection is asked about how it is set.
def Sql.Door.asked: List Text := ["show transaction_isolation", "show timezone", "show datestyle"]

--| What is wrong with the answers to [`Sql.Door.asked`], if anything.
def Sql.Door.unlike (answers: List (List (List (Option Text)))): Option Text :=
  let otherwise := (name asked found: Text) =>
    Some
      "the connection's ${name} is ${found}, though it was asked to be ${asked}, the only one the library reads dates and times in: the database, or a pooler in front of it, sets ${name} itself"
  match answers with
    | [[[Some level]], [[Some zone]], [[Some style]]] =>
      if level != "serializable" then
        Some
            "the connection is not serializable, though it was asked to be: the database, or a pooler in front of it, sets transaction_isolation itself"
      else if zone != "UTC" then otherwise "TimeZone" "UTC" zone
      else if !(style.startsWith "ISO") then otherwise "DateStyle" "ISO" style
      else None
    | _ => Some "the database didn't say how the connection is set"

--| What gives a connection its limit for one statement, `most`
--| milliseconds: the server's `statement_timeout`, unless the role or the
--| database has a lower one, which stays. The answer is the limit that
--| then holds, as PostgreSQL writes it, and whether it was there before.
def Sql.Door.limiting (most: Nat): Postgres.Query :=
  let lower := "setting::bigint > 0 and setting::bigint < ${most}"
  Postgres.Query.plain
    "select set_config('statement_timeout', case when ${lower} then setting else '${most}' end, false), ${lower} from pg_settings where name = 'statement_timeout'"

--| The connection with its limit for one statement set
--| ([`Sql.Door.limiting`]), kept in its `server` for
--| [`Sql.Live.overran`] to name.
def Sql.Door.limited (door: Sql.Door tell) (connection: Postgres.Connection):
    {Net, Clock} (Result () Postgres.Failure, Postgres.Connection) :=
  -- In whole milliseconds, up; the most PostgreSQL takes is 2^31 - 1.
  let most := Nat.min 2147483647 ((door.statementWithin.toMicros + 999) / 1000)
  if most == 0 then (Ok (), connection)
  else
    match connection.ask (Sql.Door.limiting most) with
      | (Err failure, after) => (Err failure, after)
      | (Ok answer, after) =>
        match answer.rows with
          | [[Some limit, Some lower]] =>
            let whose := if lower == "t" then "statement_timeout" else "statementWithin"
            (Ok (), { after | server = [(whose, limit), ..after.server.filter (.fst != whose)] })
          | _ => (Err (OutOfTurn "the database didn't say how long a statement may take"), after)

--| The failure of a statement on the connection, with the limit named if
--| it may have reached it. The server says 57014 (`query_canceled`) of
--| that and of a statement somebody cancelled, and tells the two apart
--| only in words that depend on its language. Either way nothing of the
--| statement was saved. It is no conflict, so it is not sent again: it
--| would take as long, and hold up every other request meanwhile.
def Sql.Live.overran (connection: Postgres.Connection) (failure: Postgres.Failure): Postgres.Failure :=
  let after := (limit whose: Text) =>
    OutOfTurn
      "a statement took longer than ${limit}, waiting for other connections included, or somebody cancelled it (${whose})"
  match failure with
    | StatementRefused error if error.code == "57014" =>
      (match connection.server.lookup "statementWithin", connection.server.lookup "statement_timeout" with
        | Some limit, _ => after limit "`Sql.overPostgres` takes `(statementWithin := …)` for more"
        | _, Some limit => after limit "the limit is the database's own `statement_timeout`, for this user or for all"
        | _, _ => after "the database's `statement_timeout`" "`Sql.overPostgres` was told to set none")
    | _ => failure

--| A new connection, checked: one attempt, within the settings' limits,
--| with the notes of the check. Three things are looked at on every
--| connection, since a database can change while a service runs, and one
--| put right should be found right without a restart. The session must
--| be serializable: everything here rests on it, and a pooler that
--| drops the start-up setting would take it away without a word. Its times
--| must be written in UTC and in ISO's form, the only ones a column of
--| moments or days is read in ([`Sql.Door.unlike`]). And the live tables
--| must be the schema's ([`Sql.verify`]); a stop not in
--| `accepted` refuses the connection. Then it is given its limit for one
--| statement, which the check itself doesn't have. A refused connection is
--| closed, so nothing is held, and the next operation looks again.
def Sql.Door.connect (door: Sql.Door tell): {Net, Clock, Entropy} Result (Postgres.Connection, List Text) Text :=
  match Postgres.connect door.settings with
    | Err failure => Err "can't reach the database: ${failure.describe}"
    | Ok connection =>
      match connection.run (Sql.Door.asked.map Postgres.Query.plain) with
        | (Err failure, after) =>
          let _ := after.close
          Err "can't reach the database: ${failure.describe}"
        | (Ok answers, asked) =>
          match Sql.Door.unlike (answers.map .rows) with
            | Some why =>
              let _ := asked.close
              Err why
            | None =>
              match Sql.verify asked door.schema
                (accepted := door.accepted)
                (declared := door.declared)
                (spelled := door.spelled) with
                | (Err why, after) =>
                  let _ := after.close
                  Err "the database can't be compared with the schema: ${why}"
                | (Ok report, after) =>
                  let judged := report.allowing door.accepted
                  if judged.stops.isEmpty then
                    (match door.limited after with
                      | (Ok _, ready) => Ok (ready, judged.notes)
                      | (Err failure, last) =>
                        let _ := last.close
                        Err "can't limit how long a statement may take: ${failure.describe}")
                  else
                    let _ := after.close
                    Err "the database is not what the schema says:\n${judged.refusal door.accepted}"

--| [`Sql.Door.connect`] for a connection after the first. Its notes are
--| told, those that are new.
def Sql.Live.connect (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ())):
    {Net, Clock, Entropy, Fail | e} Result Postgres.Connection Text :=
  match door.connect with
    | Err why => Err why
    | Ok (connection, notes) =>
      let fresh := notes.filter (note => note ∉ door.told)
      if !fresh.isEmpty then door.tell fresh
      Ok connection

--| The connection if it is open, else a new one.
def Sql.Live.ready (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ())) (connection: Postgres.Connection):
    {Net, Clock, Entropy, Fail | e} Result Postgres.Connection Text :=
  if connection.isOpen then Ok connection else Sql.Live.connect door

--| One statement outside a transaction, with `left` tries left of
--| `tries`. It is sent again at a conflict and when the connection was
--| found closed before anything was sent. A read is also sent again when
--| the connection is lost under it; a write is not, since nobody knows
--| whether it was received (`write` says which this is). A constraint's
--| error is not sent again, as it is in a transaction: this statement had
--| read nothing before, so the refusal is what it would have met just
--| after the row in its way was saved.
def Sql.Live.lone (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ())) (query: Postgres.Query)
    (write: Bool) (tries doubts: Nat) (connection: Postgres.Connection):
    (left: Nat) → {Net, Clock, Entropy, Fail | e} (Result Postgres.Answer Text, Postgres.Connection)
  | Zero => (Err (Sql.Live.triedOut "the statement" tries), connection)
  | Succ left =>
    let lost := (failure: Postgres.Failure) (link: Postgres.Connection) =>
      if Postgres.Connection.worthAnother doubts left then Sql.Live.lone door query write tries (doubts + 1) link left
      else (Err "a statement was tried ${tries - left} times, and the last time: ${failure.describe}", link)
    match Sql.Live.ready door connection with
      | Err why => (Err why, connection)
      | Ok link =>
        match link.ask query with
          | (Ok answer, after) => (Ok answer, after)
          | (Err (Lost why), after) =>
            if write then
              (
                Err "the connection was lost under a write, and nobody knows whether it was saved: ${why.describe}",
                after
              )
            else lost (Lost why) after
          | (Err failure, after) =>
            if failure.isConflict then
              Sql.Live.rest tries left
              Sql.Live.lone door query write tries doubts after left
            else if failure.isLoss then lost failure after
            else
              match Sql.Live.overran after failure with
                | OutOfTurn why => (Err (if write then "${why}; nothing of it was saved" else why), after)
                | _ => (Err "the database refused a statement: ${failure.describe}", after)

--| A write of several steps, or an add, outside a transaction (`work`
--| sends it), as a transaction of its own, with `left` tries left of
--| `tries`. A clash takes back the steps before it and commits what was
--| read, as a refusal does. It runs
--| again at a conflict or what may be one ([`Sql.Live.verdict`], for
--| which `asked` says whether `work` asks first if a value is taken), and
--| when the connection is lost before `COMMIT`
--| is sent; never when `COMMIT`'s answer is lost. `doubts` counts the
--| runs that ended in the last two ([`Postgres.Connection.worthAnother`]).
def Sql.Live.together (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ()))
    (work: Sql.Live () → {Net, Clock, Entropy} (Result (Result v Sql.Clash) Postgres.Failure, Sql.Live ()))
    (asked: Bool) (tries doubts: Nat) (connection: Postgres.Connection):
    (left: Nat) → {Net, Clock, Entropy, Fail | e} (Result (Result v Sql.Clash) Text, Postgres.Connection)
  | Zero => (Err (Sql.Live.triedOut "the write" tries), connection)
  | Succ left =>
    let again := (counted: Nat) (link: Postgres.Connection) => Sql.Live.together door work asked tries counted link left
    let rested := (link: Postgres.Connection) =>
      Sql.Live.rest tries left
      again doubts link
    let doubted := (failure: Postgres.Failure) (link: Postgres.Connection) =>
      if Postgres.Connection.worthAnother doubts left then again (doubts + 1) link
      else (Err (Sql.Live.unsaved failure), link)
    let refused := (failure: Postgres.Failure) (link: Postgres.Connection) =>
      match Sql.Live.verdict door.schema failure asked with
        | Conflict => rested link
        | Clash => doubted failure link
        | Stays => (Err (Sql.Live.unsaved failure), link)
    match Sql.Live.ready door connection with
      | Err why => (Err why, connection)
      | Ok link =>
        match link.look 10 with
          | (Err failure, gone) => doubted failure gone
          | (Ok _, looked) =>
            let opened: Sql.Live () := { connection = looked, depth = 1, unsent = Postgres.Connection.opening }
            match work opened with
              | (Err failure, after) =>
                let back := after.connection.rolledBack
                if failure.isLoss then doubted failure back else refused failure back
              | (Ok result, after) =>
                let ending := if result.isErr then Postgres.Connection.declining else Postgres.Connection.saving
                match after.connection.closing ending with
                  | (Committed, closed) => (Ok result, closed)
                  | (Again, closed) => rested closed
                  -- It may be a constraint checked only at `COMMIT`.
                  | (Unsaved why, closed) => refused why closed
                  | (Unanswered why, closed) =>
                    (Err (if result.isErr then Sql.Live.unsaved (Lost why) else Sql.Live.nobodyKnows why), closed)

--| A write outside a transaction: nothing for no steps, one statement
--| for one, a transaction for more. An insert that gave no row is asked
--| about by a second statement ([`Sql.Sharing`]): a row that shares a
--| declared key by then makes `Taken` true, for the insert would be
--| refused after it too.
def Sql.Live.written (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ())) (steps: List Sql.Step)
    (judges: List Sql.Judge) (tries: Nat) (connection: Postgres.Connection):
    {Net, Clock, Entropy, Fail | e} (Result (Result () Sql.Clash) Text, Postgres.Connection) :=
  match steps with
    | [] => (Ok (Ok ()), connection)
    | [step] if !step.judged =>
      (match Sql.Live.lone door step.statement.query (write := True) tries (doubts := 0) connection tries with
        | (Err why, after) => (Err why, after)
        | (Ok answer, after) =>
          (match step.clash answer, step.unsure with
            | None, _ => (Ok (Ok ()), after)
            | Some clash, None => (Ok (Err clash), after)
            | Some clash, Some sharing =>
              match Sql.Live.lone door sharing.statement.query (write := False) tries (doubts := 0) after tries with
                | (Err why, last) => (Err why, last)
                | (Ok found, last) =>
                  if !found.rows.isEmpty then (Ok (Err clash), last)
                  -- The row in the way may have gone between the two statements, so nothing is said of a
                  -- hidden rule yet: the write goes again, with its question in the same transaction.
                  else
                    Sql.Live.together door (.writing steps judges) (asked := False) tries (doubts := 0) last tries))
    | _ => Sql.Live.together door (.writing steps judges) (Sql.Live.asksTaken steps) tries 0 connection tries

--| What a failure at a statement inside a transaction does. A conflict,
--| or what may be one ([`Sql.Live.verdict`], for which `asked` says
--| whether the write asked first if a value was taken),
--| runs the outermost transaction again; so does a lost connection, on a
--| new one, since `COMMIT` was not sent and the server rolled it back.
--| Anything else, no new connection, or a connection lost on the last
--| try, breaks the transaction: `broke`
--| answers the operation that met it, and the rest of the transaction's
--| operations are answered the same without being sent.
def Sql.Live.stopped (live: Sql.Live (Postgres.Connection → {Net, Clock, Entropy, Fail | e} a))
    (door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ())) (failure: Postgres.Failure) (asked: Bool)
    (broke: Text
      → Sql.Live (Postgres.Connection → {Net, Clock, Entropy, Fail | e} a)
      → {Net, Clock, Entropy, Fail | e} a):
    {Net, Clock, Entropy, Fail | e} a :=
  let link := live.connection.rolledBack
  let why := Sql.Live.unsaved failure
  match live.again, live.doubted, Sql.Live.verdict door.schema failure asked with
    | Some again, _, Conflict => again link
    | _, Some doubted, Clash => doubted link
    | _, Some doubted, _ if failure.isLoss =>
      (match Sql.Live.connect door with
        | Ok fresh => doubted fresh
        | Err _ => broke why (live.breaking link why))
    | _, _, _ => broke why (live.breaking link why)

--| The outermost transaction from its beginning, with `left` tries left
--| of `tries`: `resume` is the program from just after `Begin`, answered
--| `Ok`, or `Err` when the tries have run out, the last of them at a
--| conflict. `doubts` counts the runs that a constraint refused or that
--| lost the connection ([`Postgres.Connection.worthAnother`]), which are
--| run again with no wait. Nothing is sent yet: `BEGIN` waits for the
--| first statement.
def Sql.Live.beginning
    (resume: Result () Sql.Fault
      → {Net, Clock, Entropy, Fail | e} (Sql.Live (Postgres.Connection → {Net, Clock, Entropy, Fail | e} a)
        → {Net, Clock, Entropy, Fail | e} a)) (tries doubts: Nat):
    (left: Nat) → (connection: Postgres.Connection) → {Net, Clock, Entropy, Fail | e} a
  | Zero, connection =>
    resume (Err { why = Sql.Live.triedOut "the transaction" tries, busy = True }) (Sql.Live.idle connection)
  | Succ left, connection => resume (Ok ()) {
    connection,
    depth = 1,
    unsent = Postgres.Connection.opening,
    again = Some (link =>
      Sql.Live.rest tries left
      Sql.Live.beginning resume tries doubts left link),
    doubted = if Postgres.Connection.worthAnother doubts left then
      Some (Sql.Live.beginning resume tries (doubts + 1) left)
    else None
  }

--| Runs `prog` with its [`Sql`] operations performed on the PostgreSQL
--| server of `settings`, over one connection at a time, closed when
--| `prog` ends. `tries` is how many times in all a transaction, or a
--| statement outside one, is sent before giving up at a conflict with
--| another; 0 is read as 1. Two other cases stop at three, whatever
--| `tries` says: a constraint's refusal that may be a conflict and may
--| stay, and a lost connection. From the third conflict on, a short
--| random wait goes before the next try ([`Sql.Live.longest`]). A wait
--| holds up everything this copy of the program does, other requests
--| included, so a transaction that conflicts often is better made shorter
--| than given more tries.
--|
--| Every connection is checked before it is used ([`Sql.Door.connect`]):
--| it must be serializable, with its times in UTC, and the live tables must be `schema`'s by
--| [`Sql.verify`]. `accepted` lists stops of that report, word for word,
--| that the author takes on themselves. `notes` is given the first
--| connection's notes, before `prog` starts, to print or log; if it
--| fails, the connection is closed and the handler fails with its reason.
--| When a later connection has notes the first didn't, `notes` is given
--| those, and a failure of it is ignored.
--|
--| The database may be ahead of the program, for a rollout in which the
--| old copy works on beside a newer one: which migrations it goes on
--| beside, at its start as at a new connection, is the table at the top of
--| [`Sql.verify`]'s file. Each is a note.
--|
--| `tables` are the program's tables, written `(tables :=
--| [Jobs.table.described, Charges.table.described])`: each is compared
--| with `schema` before the first connection is made
--| ([`Sql.Schema.compared`]). A difference is a stop, which `accepted`
--| can pass. A column that only older versions of the program use is no
--| difference where the list says so ([`Sql.Described.withLeftOver`]).
--| A table of the schema that isn't given is a note. The list
--| must be written, so that nobody leaves it out unawares: a program with
--| no table values gives `(tables := [])`, which compares nothing and is
--| a note when the schema has tables.
--|
--| `statementWithin` is how long one statement may take, 5 seconds unless
--| given: the server ends a longer one, nothing of it is saved, and the
--| operation fails with a reason that names the limit. It is below the 8
--| seconds that [`Http.serve`] gives the request in hand when it is asked
--| to stop, so that a stop doesn't cut a write off from its answer. Each
--| connection is told once ([`Sql.Door.limited`]). A lower
--| `statement_timeout` of the role's or the database's stays, and zero sets
--| no limit. It counts the time a statement waits for a row that another
--| connection holds. It doesn't bound a whole transaction, each of whose
--| statements has the limit to itself, nor a `COMMIT`; a stop that cuts
--| off a transaction before its `COMMIT` saves nothing. The check of a
--| connection and migrations ([`Sql.Migrate`]) don't have it. A limit over
--| the settings' `replyWithin` is never reached.
--|
--| The handler needs the network, the clock and random bytes (a
--| password sign-in's nonce), and `prog` may use all three itself: a
--| token or an id from [`Entropy.bytes`] comes from the same handler
--| that is round this one. A `prog` that uses none of them needn't
--| name them.
--|
--| The handler itself fails, with `Fail`, only at the start: when a table
--| given differs from the schema, or no connection that passes the check
--| can be made. After that a broken database fails the operation that
--| met it, where the program asked; see the top of this file for
--| what is sent, what is sent again, and what each failure says of what
--| was saved.
def Sql.overPostgres (settings: Postgres.Settings) (schema: Sql.Schema) (tries: Nat := 10) (accepted: List Text := [])
    (statementWithin: Duration := Duration.ofSeconds 5) (tables: List Sql.Described)
    (notes: List Text → {Net, Clock, Entropy, Fail | e} () := _ => ())
    (prog: () → {Sql db, Net, Clock, Entropy, Fail | e} a):
    {Net, Clock, Entropy, Fail | e} a :=
  let declared := [for table in tables, check in table.checks => (table.name, check)]
  let spelled := [for table in tables, (column, words) in table.spelled => (table.name, column, words)]
  let first: Sql.Door () :=
    { settings, schema = schema.asUsedBy tables, accepted, told = [], tell = (), statementWithin, declared, spelled }
  let attempts := tries.max 1
  let own := (schema.compared tables).allowing accepted
  (if own.stops.isEmpty then ()
   else Fail.fail "the program's tables are not what the schema says:\n${own.refusal accepted}")
  match first.connect with
    | Err why => Fail.fail why
    | Ok (connection, noted) =>
      -- Later, an operation of the program's is waiting for the connection: a `notes` that fails doesn't fail it.
      let tell: List Text → {Net, Clock, Entropy, Fail | e} () := lines =>
        let _ := Fail.toResult (() => notes lines)
        ()
      let door: Sql.Door (List Text → {Net, Clock, Entropy, Fail | e} ()) := { first | told = noted, tell }
      -- A `notes` that fails stops the handler before the program starts: not with a connection held.
      (match Fail.toResult (() => notes (own.notes ++ noted)) with
        | Ok _ => ()
        | Err why =>
          let _ := connection.close
          Fail.fail why)
      let run: Sql.Live (Postgres.Connection → {Net, Clock, Entropy, Fail | e} a) → {Net, Clock, Entropy, Fail | e} a :=
        handle Fail.toResult prog with
          | return outcome => live =>
            let _ := live.connection.rolledBack.close
            if 0 < live.depth then
              (match outcome with
                | Err why => Fail.fail why
                | Ok _ => Fail.fail "the program ended inside a transaction, which was taken back")
            else outcome.orFail
          | Sql.ask statement, resume => live =>
            match live.broken with
              | Some why => resume (Sql.Answer.Broken why) live
              | None =>
                if 0 < live.depth then
                  (match live.send [statement.query] with
                    | (Ok [answer], after) => resume (Sql.Answer.ofPostgres answer) after
                    | (Ok _, after) =>
                      Sql.Live.stopped after door (OutOfTurn "one statement was not given one answer") False (why now =>
                        resume (Sql.Answer.Broken why) now)
                    | (Err failure, after) =>
                      Sql.Live.stopped after door failure False (why now => resume (Sql.Answer.Broken why) now))
                else
                  (match Sql.Live.lone door statement.query (write := False) attempts 0 live.connection attempts with
                    | (Ok answer, after) => resume (Sql.Answer.ofPostgres answer) (Sql.Live.idle after)
                    | (Err why, after) => resume (Sql.Answer.Broken why) (Sql.Live.idle after))
          | Sql.write write, resume => live =>
            match write.refused, live.broken with
              | Some clash, _ => resume (Ok (Err clash)) live
              | None, Some why => resume (Err why) live
              | None, None =>
                if 0 < live.depth then
                  -- A write of one step has nothing before it to take back, so it needs no savepoint.
                  let sent :=
                    if 1 < write.steps.length then live.guarded (.writing write.steps write.judges)
                    else live.writing write.steps write.judges
                  (match sent with
                    | (Err failure, after) =>
                      Sql.Live.stopped after door failure (Sql.Live.asksTaken write.steps) (why now =>
                        resume (Err why) now)
                    | (Ok result, after) => resume (Ok result) after)
                else
                  (match Sql.Live.written door write.steps write.judges attempts live.connection with
                    | (Ok result, after) => resume (Ok result) (Sql.Live.idle after)
                    | (Err why, after) => resume (Err why) (Sql.Live.idle after))
          | Sql.add add, resume => live =>
            match add.refused, live.broken with
              | Some clash, _ => resume (Ok (Err clash)) live
              | None, Some why => resume (Err why) live
              | None, None =>
                if 0 < live.depth then
                  (match live.guarded (.adding add) with
                    | (Err failure, after) =>
                      Sql.Live.stopped after door failure False (why now => resume (Err why) now)
                    | (Ok result, after) => resume (Ok result) after)
                else
                  (match Sql.Live.together door (.adding add) (asked := False) attempts 0 live.connection attempts with
                    | (Ok result, after) => resume (Ok result) (Sql.Live.idle after)
                    | (Err why, after) => resume (Err why) (Sql.Live.idle after))
          | Sql.mark mark, answered => live =>
            -- Only `beginning` says that a transaction was `busy`: whatever else goes wrong may do so each time.
            let resume := (said: Result () Text) => answered (said.mapError (why => { why }))
            match mark, live.broken with
              | Unmeant _, _ => resume (Ok ()) live
              | Spoil _, Some _ => resume (Ok ()) live
              | Spoil why, None =>
                if live.depth == 0 then resume (Ok ()) live
                else resume (Ok ()) (live.breaking live.connection.rolledBack (Sql.Live.spoiled why))
              | Begin _, None =>
                if live.depth == 0 then
                  (match Sql.Live.ready door live.connection with
                    | Err why => resume (Err why) live
                    | Ok link =>
                      (match link.look 10 with
                        | (Ok _, looked) => Sql.Live.beginning answered attempts 0 attempts looked
                        | (Err _, gone) =>
                          (match Sql.Live.connect door with
                            | Ok fresh => Sql.Live.beginning answered attempts 0 attempts fresh
                            | Err why => resume (Err why) (Sql.Live.idle gone))))
                else
                  resume (Ok ()) { live |
                    depth = live.depth + 1,
                    unsent = live.unsent ++ [Postgres.Query.plain "SAVEPOINT nested"]
                  }
              -- A transaction begun inside a broken one is not begun: its `Begin` fails where it stands.
              | Begin _, Some why => resume (Err why) live
              | _, Some why =>
                resume
                  (Err why)
                  (if 1 < live.depth then { live | depth = live.depth - 1 } else Sql.Live.idle live.connection)
              | Commit _, None =>
                if live.depth == 0 then resume (Err "a transaction was committed that was never begun") live
                else if 1 < live.depth then
                  resume (Ok ()) { live |
                    depth = live.depth - 1,
                    unsent = live.unsent ++ [Postgres.Query.plain "RELEASE SAVEPOINT nested"]
                  }
                else if !live.begun then resume (Ok ()) (Sql.Live.idle live.connection)
                else
                  (match live.connection.closing (live.unsent ++ Postgres.Connection.saving) with
                    | (Committed, after) => resume (Ok ()) (Sql.Live.idle after)
                    | (Again, after) =>
                      (match live.again with
                        | Some again => again after
                        | None => resume (Err "a conflict, and no transaction to run again") (Sql.Live.idle after))
                    | (Unsaved why, after) =>
                      (match live.doubted, Sql.Live.verdict schema why False with
                        -- A constraint checked only at `COMMIT`.
                        | Some doubted, Clash => doubted after
                        | _, _ => resume (Err (Sql.Live.unsaved why)) (Sql.Live.idle after))
                    | (Unanswered why, after) => resume (Err (Sql.Live.nobodyKnows why)) (Sql.Live.idle after))
              | TakeBack _, None =>
                if live.depth == 0 then resume (Err "a transaction was taken back that was never begun") live
                else if 1 < live.depth then
                  resume (Ok ()) { live |
                    depth = live.depth - 1,
                    unsent = live.unsent
                      ++ [
                        Postgres.Query.plain "ROLLBACK TO SAVEPOINT nested",
                        Postgres.Query.plain "RELEASE SAVEPOINT nested"
                      ]
                  }
                else if !live.begun then resume (Ok ()) (Sql.Live.idle live.connection)
                else
                  (match live.connection.closing Postgres.Connection.declining with
                    | (Committed, after) => resume (Ok ()) (Sql.Live.idle after)
                    | (Again, after) =>
                      (match live.again with
                        | Some again => again after
                        | None => resume (Err "a conflict, and no transaction to run again") (Sql.Live.idle after))
                    | (Unsaved why, after) => resume (Err (Sql.Live.unsaved why)) (Sql.Live.idle after)
                    | (Unanswered why, after) => resume (Err (Sql.Live.unsaved (Lost why))) (Sql.Live.idle after))
      run (Sql.Live.idle connection)
