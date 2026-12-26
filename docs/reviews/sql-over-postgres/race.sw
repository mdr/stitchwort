-- Several sessions that go for the same few keys at once, through
-- `Sql.overPostgres` itself (SW-8393; race.sh runs it):
--
--   race seed PORT SEED ROUNDS           the rows each round begins with
--   race work PORT SEED ROUNDS WORKER    one of the sessions
--   race judge PORT SEED ROUNDS          were the answers some order's?
--
-- A round is a few rows of its own and one to three operations for each
-- of the sessions, which begin it together. What the seed gives is the
-- same in all of these. Each session keeps the answers it got. The
-- judge then runs the same operations on the model, one at a time, and
-- looks for an order of them, each session's own kept, in which every
-- answer is the model's and the rows left are the model's. PostgreSQL's
-- serializable transactions promise that there is one, and the handler
-- owes the same: a write refused for a row its transaction couldn't see
-- must be run again and not come out as a failure.
import Std (
  Bool,
  Clock,
  DecEq,
  Entropy,
  ExitStatus,
  Fail,
  IO,
  List,
  Nat,
  Net,
  Option,
  Postgres,
  Random,
  Result,
  Sql,
  State,
  Text,
  Throw
)
import Std.Sql.Clash (Taken)
import Std.Sql.Kind (IntegerKind)

@[sql]
type Place = { id: Nat, hall: Nat, seat: Nat, code: Option Nat }

--| `id` is made by the database.
@[sql]
type Note = { id: Nat, label: Nat, shelf: Nat, spot: Nat }

@[sql]
type Counter = { id: Nat, held: Nat }

type House = { places: List Place, notes: List Note, counters: List Counter }

def Places.table: Sql.Table House Place :=
  Sql.table .places (key := .id) |> .withUnique .code |> .withUniqueAll (.hall, .seat)

def Notes.table: Sql.Table House Note :=
  Sql.table .notes (key := .id) |> .withMade .id |> .withUnique .label |> .withUniqueAll (.shelf, .spot)

def Counters.table: Sql.Table House Counter := Sql.table .counters (key := .id)

def schema: Sql.Schema :=
  let number := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  {
    tables = [
      {
        name = "places",
        columns = [number "id", number "hall", number "seat", { number "code" | nullable = True }],
        key = ["id"],
        unique = [["code"], ["hall", "seat"]],
        references = []
      },
      {
        name = "notes",
        columns = [{ number "id" | made = True }, number "label", number "shelf", number "spot"],
        key = ["id"],
        unique = [["label"], ["shelf", "spot"]],
        references = []
      },
      { name = "counters", columns = [number "id", number "held"], key = ["id"], unique = [], references = [] }
    ]
  }

-- What a session does

type Op =
  | AddPlace (place: Place)
  | ChangePlace (place: Place)
  | PutPlace (place: Place) -- `insertOrChange`, into a table with unique columns
  | PutCounter (id held: Nat) -- and into one with none, a single statement
  | RemovePlace (id: Nat)
  | SetCode (id: Nat) (code: Option Nat)
  | SetHall (id hall: Nat)
  | SetHallAndSeat (id hall seat: Nat)
  | AddNote (label shelf spot: Nat)
  | SetLabel (id label: Nat)
  | SetShelf (id shelf: Nat)
  | CountUp (id: Nat) -- reads the counter and writes one more
  | TakeEmptyHall (place: Place) -- adds the place if its hall has none
  | NextHall (id own: Nat) -- moves the place to the hall after the last one that has a place
  | CodeThenPlace (id code: Nat) (place: Place) -- two writes in one transaction, the second whatever the first's answer

def told (saved: Result a Sql.Clash): Text := match saved with
  | Ok _ => "saved"
  | Err (Taken table) => "taken ${table}"
  | Err clash => "refused ${clash}"

def written (write: Sql.Write House): {Sql House, Fail} Text := told write.save

--| Reads this many times what nobody writes.
def look (times: Nat): {Sql House, Fail} () :=
  let _ := (0 ..< times).map (_ => (Counters.table.all.whereIs .id 0).fetch.length)
  ()

--| What the operation does, in a transaction or as one write.
@[allow "split-transaction"] -- [`Step.perform`] puts the operations that read first in a transaction
def Op.body (op: Op): {Sql House, Fail} Text := match op with
  | AddPlace place => written (Places.table.insert place)
  | ChangePlace place => written (Places.table.change place)
  | PutPlace place => written (Places.table.insertOrChange place)
  | PutCounter id held => written (Counters.table.insertOrChange { id, held })
  | RemovePlace id => written (Places.table.delete .id (Sql.is id))
  | SetCode id code => written (Places.table.set [Sql.to .code code] .id (Sql.is id))
  | SetHall id hall => written (Places.table.set [Sql.to .hall hall] .id (Sql.is id))
  | SetHallAndSeat id hall seat => written (Places.table.set [Sql.to .hall hall, Sql.to .seat seat] .id (Sql.is id))
  | AddNote label shelf spot => told (Notes.table.add (id => { id, label, shelf, spot })).save
  | SetLabel id label => written (Notes.table.set [Sql.to .label label] .id (Sql.is id))
  | SetShelf id shelf => written (Notes.table.set [Sql.to .shelf shelf] .id (Sql.is id))
  | CountUp id =>
    (match (Counters.table.all.whereIs .id id).fetch with
      | [counter] =>
        "from ${counter.held}, ${written (Counters.table.set [Sql.to .held (counter.held + 1)] .id (Sql.is id))}"
      | _ => "no counter")
  | TakeEmptyHall place =>
    let there := (Places.table.all.whereIs .hall place.hall).fetch.length
    if there == 0 then "empty, ${written (Places.table.insert place)}" else "${there} there"
  | NextHall id own =>
    let taken := (Places.table.all.where .hall (Sql.atLeast own) |> .where .hall (Sql.atMost (own + 99))).fetch
    let last := (taken.map .hall).foldLeft own Nat.max
    look 3 -- time for somebody else to take it
    "to ${last + 1}, ${written (Places.table.set [Sql.to .hall (last + 1)] .id (Sql.is id))}"
  | CodeThenPlace id code place =>
    let first := written (Places.table.set [Sql.to .code (Some code)] .id (Sql.is id))
    "${first}, then ${written (Places.table.insert place)}"

def Op.kind (op: Op): Text := match op with
  | AddPlace _ => "add a place"
  | ChangePlace _ => "change a place"
  | PutPlace _ => "put in a place"
  | PutCounter _ _ => "put in a counter"
  | RemovePlace _ => "remove a place"
  | SetCode _ _ => "set a code"
  | SetHall _ _ => "set a hall"
  | SetHallAndSeat _ _ _ => "set a hall and a seat"
  | AddNote _ _ _ => "add a note"
  | SetLabel _ _ => "set a label"
  | SetShelf _ _ => "set a shelf"
  | CountUp _ => "count up"
  | TakeEmptyHall _ => "take an empty hall"
  | NextHall _ _ => "move to the next hall"
  | CodeThenPlace _ _ _ => "set a code, then add a place"

--| Whether the operation is right only as one transaction.
def Op.needsOne (op: Op): Bool := match op with
  | CountUp _ | TakeEmptyHall _ | NextHall _ _ | CodeThenPlace _ _ _ => True
  | _ => False

--| `looks` are reads before the operation in its transaction, of rows that
--| have nothing to do with it. The first one fixes what the transaction
--| sees, so with more of them more is saved by others that it can't see.
type Step = { op: Op, inTransaction: Bool, looks: Nat }

def Step.perform (step: Step): {Sql House, Fail} Text :=
  if step.inTransaction then
    match Throw.toResult (() =>
      Sql.transaction (busy := _ => "busy") (() =>
        look step.looks
        step.op.body)) with
      | Ok answer => answer
      | Err why => why
  else step.op.body

-- What the seed gives

type Round = { start: House, sessions: List (List Step) }

--| Every number of a round is in its own hundred, so rounds share nothing.
def genPlace (own: Nat): {State Nat} Place := {
  id = own + Random.drawBelow 4,
  hall = own + Random.drawBelow 3,
  seat = Random.drawBelow 2,
  code = if Random.drawChance 3 then None else Some (own + Random.drawBelow 3)
}

def genPlaceOp (own: Nat): {State Nat} Op :=
  let place := genPlace own
  match Random.drawBelow 13 with
    | 0 | 1 => AddPlace place
    | 2 => ChangePlace place
    | 3 => RemovePlace place.id
    | 4 | 5 => SetCode (own + Random.drawBelow 2) place.code
    | 6 | 7 => SetHall (own + Random.drawBelow 2) place.hall
    | 8 => SetHallAndSeat (own + Random.drawBelow 2) place.hall place.seat
    | 9 => TakeEmptyHall place
    | 10 | 11 => PutPlace place
    | _ => CodeThenPlace (own + Random.drawBelow 2) (own + Random.drawBelow 3) place

def genNoteOp (own: Nat): {State Nat} Op := match Random.drawBelow 4 with
  | 0 => SetLabel (own + Random.drawBelow 2) (own + Random.drawBelow 4)
  | 1 | 2 => SetShelf (own + Random.drawBelow 2) (own + Random.drawBelow 3)
  | _ => AddNote (own + Random.drawBelow 4) (own + Random.drawBelow 3) (Random.drawBelow 2)

--| An insert or an add, which looks at nothing, of values that no row has
--| at the start.
def genBlind (own session: Nat) (ofPlaces: Bool): {State Nat} Op :=
  if ofPlaces then
    (if Random.drawChance 3 then PutPlace else AddPlace) {
      id = own + 2 + session,
      hall = own + 2 + Random.drawBelow 2,
      seat = 0,
      code = Some (own + 1 + Random.drawBelow 3)
    }
  else AddNote (own + 2 + Random.drawBelow 3) (own + 2 + Random.drawBelow 2) 0

--| A `set` of one of the same values on a row of the session's own.
def genSet (own session: Nat) (ofPlaces: Bool): {State Nat} Op :=
  let id := own + session % 2
  match (ofPlaces, Random.drawBelow 2) with
    | (True, 0) => SetCode id (Some (own + 1 + Random.drawBelow 3))
    | (True, _) => SetHall id (own + 2 + Random.drawBelow 2)
    | (False, 0) => SetLabel id (own + 2 + Random.drawBelow 3)
    | (False, _) => SetShelf id (own + 2 + Random.drawBelow 2)

def genAny (own: Nat) (ofPlaces: Bool): {State Nat} Op :=
  if Random.drawChance 6 then CountUp own
  else if Random.drawChance 6 then PutCounter (own + Random.drawBelow 3) (Random.drawBelow 9)
  else if ofPlaces then genPlaceOp own
  else genNoteOp own

--| Session 0 moves a place to the next free hall while the others add
--| places to one hall after another: in each run it may find that the hall
--| it chose has been taken by a place it couldn't see, several runs in a
--| row. Their looks make them last as long as that takes.
def genChase (own: Nat): List (List Step) := (0 ..< 4).map (session =>
  if session == 0 then [{ op = NextHall own own, inTransaction = True, looks = 0 }]
  else
    (0 ..< 5).map (turn =>
      let number := own + 2 + 3 * turn + session - 1
      { op = AddPlace { id = number, hall = number, seat = 0, code = None }, inTransaction = True, looks = 3 }))

--| A round is about places or about notes, so that its sessions meet. In
--| half the rounds every session does any of the operations. In a quarter
--| two only insert and two only `set`, which is how a write is refused for
--| a row not seen (23505): had the inserting one looked first, as a `set`
--| does, PostgreSQL would have called it a conflict (40001). The last
--| quarter is [`genChase`].
def genRound (round: Nat): {State Nat} Round :=
  let own := round * 100 + 100
  let ofPlaces := Random.drawChance 2
  let kind := Random.drawBelow 4
  let start: House := {
    places = [
      { id = own, hall = own, seat = 0, code = Some own },
      { id = own + 1, hall = own + 1, seat = 0, code = None }
    ],
    notes = [
      { id = own, label = own, shelf = own, spot = 0 },
      { id = own + 1, label = own + 1, shelf = own + 1, spot = 0 }
    ],
    counters = [{ id = own, held = 0 }]
  }
  let sessions := (0 ..< 4).map (session =>
    (0 ..= Random.drawBelow 3).map (_ =>
      let op :=
        if kind < 2 then genAny own ofPlaces
        else if session < 2 then genBlind own session ofPlaces
        else genSet own session ofPlaces
      { op, inTransaction = op.needsOne ∨ Random.drawChance 2, looks = Random.drawBelow 5 }))
  { start, sessions = if kind == 3 then genChase own else sessions }

def roundOf (seed round: Nat): Round := Random.eval (seed * 1000003 + round) (() => genRound round)

-- The database, apart from the handler

def settings (port: Nat): Postgres.Settings :=
  { address = { host = "127.0.0.1", port }, user = "desk", database = "desk" }

--| Asks on a connection beside the handler's.
def asked (connection: Postgres.Connection) (query: Postgres.Query):
    {Net, Clock, Fail} (List (List (Option Text)), Postgres.Connection) :=
  match connection.ask query with
    | (Ok answer, after) => (answer.rows, after)
    | (Err failure, _) => Fail.fail "beside the handler: ${failure.describe}"

--| A connection beside the handler's. The library's are serializable. This
--| one is read committed, so that it sees the others come to a round
--| while it waits, and is in no conflict.
def opened (port: Nat): {Net, Clock, Entropy, Fail} Postgres.Connection := match Postgres.connect (settings port) with
  | Ok connection => (asked connection { text = "set default_transaction_isolation = 'read committed'" }).snd
  | Err failure => Fail.fail "can't connect: ${failure.describe}"

--| Says what the session answered in the round before, and waits until
--| all four have.
def arrive (connection: Postgres.Connection) (round session: Nat) (answers: List Text):
    {Net, Clock, Fail} Postgres.Connection :=
  let (_, told) := asked connection {
    text = "insert into race.answers select $1, $2, ordinality, line from unnest(string_to_array($3, E'\\n')) with ordinality as l (line, ordinality)",
    values = [Some round.toText, Some session.toText, Some (answers.joinWith "\n")]
  }
  let (_, after) := asked told { text = "select race.meet($1)", values = [Some round.toText] }
  after

def nested (rows: List Text): Text := rows.joinWith ", "

def shown (value: Option Nat): Text := match value with
  | Some number => number.toText
  | None => "null"

def fill (port seed rounds: Nat): {Net, Clock, Entropy, Fail} () :=
  let starts := (0 ..< rounds).map (round => (roundOf seed round).start)
  let places :=
    [for start in starts, place in start.places => "(${place.id}, ${place.hall}, ${place.seat}, ${shown place.code})"]
  let notes := [for start in starts, note in start.notes => "(${note.id}, ${note.label}, ${note.shelf}, ${note.spot})"]
  let counters := [for start in starts, counter in start.counters => "(${counter.id}, ${counter.held})"]
  let _ :=
    [
      "insert into places values ${nested places}",
      "insert into notes overriding system value values ${nested notes}",
      "insert into counters values ${nested counters}"
    ].foldLeft
      (opened port)
      (connection text => (asked connection { text }).snd)
  ()

def work (port seed rounds session: Nat): {Net, Clock, Entropy, Fail} () :=
  let beside := opened port
  Sql.overPostgres
    (settings port)
    schema
    (tables := [Places.table.described, Notes.table.described, Counters.table.described])
    (() =>
      let (last, answers) := (0 ..< rounds).foldLeft (beside, ["ready"]) ((connection, before) round =>
        let steps := ((roundOf seed round).sessions.get session).getOr []
        let together := arrive connection round session before
        (
          together,
          steps.map (step =>
            match Fail.toResult (() => step.perform) with
              | Ok answer => answer
              | Err why if why == Sql.Live.triedOut "the write" 10 => "busy"
              | Err why => "failed: ${why.replace "\n" " "}")
        ))
      let _ := arrive last rounds session answers
      ())

-- Judging

--| A point some order comes to: each session's operations still to be
--| placed, with their answers, and the rows.
type Point = { left: List (List (Step, Text)), rows: House }

--| The point after one more operation of a session's, if its answer is
--| the model's there. One that was answered `busy` saved nothing.
def Point.after (point: Point) (session: Nat): Option Point := match (point.left.get session).getOr [] with
  | [] => None
  | [(step, answer), ..rest] =>
    let left := point.left.set session rest
    if answer == "busy" then Some { left, rows = point.rows }
    else
      match Fail.toResult (() => Sql.onModel point.rows Sql.Way.Kept (() => step.perform)) with
        | Ok (rows, said) if said == answer => Some { left, rows }
        | _ => None

def sameRows [auto eq: DecEq a] (these those: List a): Bool :=
  these.length == those.length ∧ these.all (row => row ∈ those) ∧ those.all (row => row ∈ these)

--| Rows compared as a set, and a note's number only if it had one at the
--| start: which the database makes is nobody's to say.
def alike (start one other: House): Bool :=
  let known := (note: Note) => if start.notes.any (.id == note.id) then note else { note | id = 0 }
  sameRows one.places other.places
    ∧ sameRows (one.notes.map known) (other.notes.map known)
    ∧ sameRows one.counters other.counters

--| The points one operation on from these, each once.
def next (start: House) (points: List Point): List Point :=
  let reached := points.flatMap (point => (0 ..< 4).filterMap (session => point.after session))
  reached.foldLeft [] (kept point =>
    if kept.any (other => other.left.map .length == point.left.map .length ∧ alike start other.rows point.rows) then
      kept
    else [point, ..kept])

--| Whether some order gives the answers and the rows left.
def Round.explained (round: Round) (answers: List (List Text)) (final: House): Bool :=
  let left := round.sessions.zip answers |> .map ((steps, said) => steps.zip said)
  let ends := (0 ..< left.sumBy .length).foldLeft [{ left, rows = round.start }] (points _ => next round.start points)
  ends.any (point => alike round.start point.rows final)

def numbers (row: List (Option Text)): List (Option Nat) := row.map (.flatMap .toNat)

--| The rows and the answers of a round, as the tables have them now.
def found (connection: Postgres.Connection) (round: Nat):
    {Net, Clock, Fail} (House, List (List Text), Postgres.Connection) :=
  let own := [Some (round + 1).toText]
  let (places, a) :=
    asked connection { text = "select id, hall, seat, code from places where hall / 100 = $1", values = own }
  let (notes, b) := asked a { text = "select id, label, shelf, spot from notes where label / 100 = $1", values = own }
  let (counters, c) := asked b { text = "select id, held from counters where id / 100 = $1", values = own }
  -- A round's answers are said on arriving at the next.
  let (lines, d) :=
    asked c { text = "select session, line from race.answers where round = $1 order by session, place", values = own }
  let house: House := {
    places = places.filterMap (row =>
      match numbers row with
        | [Some id, Some hall, Some seat, code] => Some { id, hall, seat, code }
        | _ => None),
    notes = notes.filterMap (row =>
      match numbers row with
        | [Some id, Some label, Some shelf, Some spot] => Some { id, label, shelf, spot }
        | _ => None),
    counters = counters.filterMap (row =>
      match numbers row with
        | [Some id, Some held] => Some { id, held }
        | _ => None)
  }
  let answers := (0 ..< 4).map (session =>
    lines.filterMap (match
      | [Some who, Some line] if who == session.toText => Some line
      | _ => None))
  (house, answers, d)

--| What became of the operations of one kind, by their answers.
type Fate = {
  kind: Text,
  made: Nat := 0,
  saved: Nat := 0, -- its write, or both of its two
  taken: Nat := 0, -- one of them
  other: Nat := 0 -- busy, failed, or wrote nothing for what it read
}

def Fate.count (fate: Fate) (answer: Text): Fate :=
  let made := fate.made + 1
  if answer.contains "taken" then { fate | made, taken = fate.taken + 1 }
  else if answer.contains "saved" then { fate | made, saved = fate.saved + 1 }
  else { fate | made, other = fate.other + 1 }

--| A line for each kind of operation, one that the seed never made too.
def fates: List Fate :=
  let place: Place := { id = 0, hall = 0, seat = 0, code = None }
  [
    AddPlace place,
    ChangePlace place,
    PutPlace place,
    PutCounter 0 0,
    RemovePlace 0,
    SetCode 0 None,
    SetHall 0 0,
    SetHallAndSeat 0 0 0,
    AddNote 0 0 0,
    SetLabel 0 0,
    SetShelf 0 0,
    CountUp 0,
    TakeEmptyHall place,
    NextHall 0 0,
    CodeThenPlace 0 0 place
  ].map
    (op => { kind = op.kind })

--| What the rounds came to. The first five that are wrong are printed.
type Tally = {
  saved: Nat := 0,
  taken: Nat := 0,
  busy: Nat := 0,
  failed: Nat := 0,
  unexplained: Nat := 0,
  shown: Nat := 0,
  fates: List Fate := fates
}

def judge (port seed rounds: Nat): {Net, Clock, Entropy, Fail, IO} ExitStatus :=
  let (_, tally) := (0 ..< rounds).foldLeft (opened port, ({}: Tally)) ((connection, tally) number =>
    let round := roundOf seed number
    let (final, answers, after) := found connection number
    let said := answers.concat
    let count := (part: Text) => (said.filter (.contains part)).length
    let failed := count "failed: "
    -- A failure is a fault by itself, and says nothing the model could.
    let whole := answers.map .length == round.sessions.map .length
    let fits := whole ∧ (0 < failed ∨ round.explained answers final)
    if failed == 0 ∧ fits ∨ 5 ≤ tally.shown then ()
    else
      IO.print
        "${if 0 < failed then "FAILED" else "NO ORDER GIVES THIS"}: round ${number} of seed ${seed}, from ${round.start}"
      (round.sessions.zip answers).withIndex.forEach ((session, (steps, lines)) =>
        (steps.zip lines).forEach ((step, line) => IO.print "  session ${session}: ${step} -> ${line}"))
      IO.print "  left: ${final}"
    (
      after,
      {
        saved = tally.saved + count "saved",
        taken = tally.taken + count "taken",
        busy = tally.busy + count "busy",
        failed = tally.failed + failed,
        unexplained = tally.unexplained + (if fits then 0 else 1),
        shown = tally.shown + (if failed == 0 ∧ fits then 0 else 1),
        fates = (round.sessions.zip answers |> .flatMap ((steps, lines) => steps.zip lines)).foldLeft tally.fates
          (fates (step, answer) => fates.map (fate => if fate.kind == step.op.kind then fate.count answer else fate))
      }
    ))
  IO.print
    "seed ${seed}: ${rounds} rounds; ${tally.saved} writes saved, ${tally.taken} taken, ${tally.busy} busy, ${tally.failed} failed; ${tally.unexplained} rounds no order gives"
  let cell := (number: Nat) => number.toText.padLeft 7 ' '
  IO.print "${"operation".padRight 30 ' '}   made  saved  taken  other"
  tally.fates.forEach (fate =>
    IO.print "${fate.kind.padRight 30 ' '}${cell fate.made}${cell fate.saved}${cell fate.taken}${cell fate.other}")
  let starved := tally.fates.filter (.saved == 0)
  if !starved.isEmpty then IO.print "never saved, so this run doesn't test it: ${(starved.map .kind).joinWith "; "}"
  if tally.failed + tally.unexplained == 0 ∧ starved.isEmpty then ExitStatus.success else ExitStatus.failure

def main (): {IO} ExitStatus :=
  let ended := Net.real (() =>
    Entropy.system (() =>
      Clock.real (() =>
        Fail.toResult (() =>
          match IO.args () with
            | [what, ..rest] =>
              (match (what, rest.map .toNat) with
                | ("seed", [Some port, Some seed, Some rounds]) =>
                  fill port seed rounds
                  ExitStatus.success
                | ("work", [Some port, Some seed, Some rounds, Some session]) =>
                  work port seed rounds session
                  ExitStatus.success
                | ("judge", [Some port, Some seed, Some rounds]) => judge port seed rounds
                | _ => Fail.fail "usage: seed|work|judge PORT SEED ROUNDS [SESSION]")
            | [] => Fail.fail "usage: seed|work|judge PORT SEED ROUNDS [SESSION]"))))
  match ended with
    | Ok status => status
    | Err why =>
      IO.print "failed: ${why}"
      ExitStatus.failure
