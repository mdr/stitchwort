import Sql.Answer (Known, Broken)
import Sql.Attempts (Last, Then, OrEnds, OrGoesOn, Stuck)
import Sql.Attempts.Next (Over, Onwards)
import Sql.Attempts.Turn (Arrives, GoesOn, Fails, Lands, Stops)
import Sql.Mark (Begin, Unmeant)

--| What it means that a handler keeps a rule even when the database fails
--| it.
--|
--| A database's `Fail` may be caught, and the program may go on: say that
--| the caller should ask again, or look whether a write arrived.
--| [`Sql.keeps`] says nothing of that, because the model it is about never
--| fails. [`Sql.keepsThroughFailures`] is the same statement with failures
--| in it.
--|
--| Like `Sql.keeps` it cuts what a handler does into pieces, one operation
--| or one whole transaction each. Here each piece may also fail. The
--| program is then told why, as a `Fail`, and the piece was either not
--| saved, or saved with nobody knowing, perhaps only later.
--|
--|   import Std (Fail, Result, Sql, Text)
--|
--|   @[sql]
--|   type Courier = { id: Nat, name: Text }
--|
--|   type Depot = { couriers: List Courier }
--|
--|   def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id)
--|
--|   def names: {Sql Depot, Fail} List Text := Couriers.table.all.fetch.map .name
--|
--|   --| Nobody catches a failure, so the proof doesn't mention one.
--|   theorem namesKeeps ∀ (rule: Depot → Prop) (depot: Depot) (way: Sql.Way) (why: Text) (before: rule depot):
--|       Sql.keepsThroughFailures rule depot way why (() => Fail.toResult (() => names)) :=
--|     before
--|
--|   --| Asks a second time if the first fails.
--|   def patient: {Sql Depot, Fail} List Text := match Fail.toResult (() => names) with
--|     | Ok found => found
--|     | Err _ => names
--|
--|   --| A pair: the first piece gone well, and what the program does if it
--|   --| failed, from whatever depot it finds then.
--|   theorem patientKeeps ∀ (rule: Depot → Prop) (depot: Depot) (way: Sql.Way) (why: Text) (before: rule depot):
--|       Sql.keepsThroughFailures rule depot way why (() => Fail.toResult (() => patient)) :=
--|     (before, now why kept => kept)
--|
--| [`Sql.everyMixtureKeepsThroughFailures`] is the step from one request to
--| a service.
-- docs/proposals/outside-a-transaction.md, §6, is the design (SW-8142).

--| What a program does to its database, piece by piece, when each piece may
--| fail. The first two are the ends of a piece that went well: `Last left
--| answer` leaves the state `left` and the program is over; after `Then
--| left rest` it goes on with `rest`, from whatever state it finds, and
--| with the reason it is given if that piece fails.
--|
--| The other two begin a piece, and `well` is the piece if it goes well.
--| If it fails, the program of `OrEnds` ends there and answers `answer`,
--| and the one of `OrGoesOn` uses the database again, with `rest`.
--|
--| `Stuck text`, as in [`Sql.Pieces`]: the program asked for `text`, which
--| has no meaning on the model, so what it does isn't known.
type Sql.Attempts (db: Type) (a: Type) =
  | Last (left: db) (answer: a)
  | Then (left: db) (rest: db → Text → Sql.Attempts db a)
  | OrEnds (well: Sql.Attempts db a) (answer: a)
  | OrGoesOn (well: Sql.Attempts db a) (rest: db → Text → Sql.Attempts db a)
  | Stuck (text: Text)

--| `well`, or, if it fails, what `failed` does. `failed` is the program
--| after the failure, so it has no transaction open and its next operation
--| is another piece: it is a `Last` or a `Then`, and the state in it is
--| not looked at, since a failure doesn't say what state it left.
--|
--| The third case is reached only by a program that sends an `Unmeant`
--| itself there, whose `failed` is a `Stuck`; then nothing can be proved
--| of it. Otherwise it only makes the function total.
--| [`Sql.attempts`] resumes the failed program with the database used and
--| no transaction open. From there [`Sql.Attempts.World.attempt`] gives a
--| `Then` for every operation and every `Begin`, a `Commit`, `TakeBack` or
--| `Spoil` leaves it so, and a return is a `Last`. (A type with only those
--| two shapes would move this case to where that type is made, not remove
--| it: the failed program is resumed as an `Attempts` like any other.)
def Sql.Attempts.orFails (well failed: Sql.Attempts db a): Sql.Attempts db a := match failed with
  | Last _ answer => OrEnds well answer
  | Then _ rest => OrGoesOn well rest
  | _ => OrGoesOn well (_ _ => failed)

--| A program inside a piece: the model as [`Sql.onModel`] holds it, whether
--| the program has used the database yet, and what it is told if this
--| piece fails.
type Sql.Attempts.World (db: Type) = {
  world: Sql.World db,
  used: Bool,
  why: Text
}

--| The program after a failure. What failed may be saved after all, with
--| the numbers it had and the rows in the orders it read them, so the
--| program's next adds and reads have others.
def Sql.Attempts.World.failed (inside: Sql.Attempts.World db): Sql.Attempts.World db :=
  { inside | world = { inside.world | way = inside.world.way.failed } }

--| Whether the next failure is of a transaction that was only `busy`.
def Sql.Attempts.World.busy (inside: Sql.Attempts.World db): Bool := inside.world.way.busy.head.getOr False

--| Does an operation, or begins a transaction. Inside an open transaction
--| it goes `well`: a transaction fails as a whole, at its beginning.
--| Outside one it is a piece of its own, which may fail; and if the
--| program has used the database before, there is a gap first. Whether a
--| failure is of a transaction that was only `busy`, the way says.
def Sql.Attempts.World.attempt (inside: Sql.Attempts.World db)
    (well: Sql.Attempts.World db → Sql.Attempts db a) (failed: Sql.Fault → Sql.Attempts.World db → Sql.Attempts db a):
    Sql.Attempts db a :=
  match inside.world.kept, inside.used with
    | [_, .._], _ => well inside
    | [], False =>
      let begun := { inside | used = True }
      (well begun).orFails (failed { why = inside.why, busy = inside.busy } begun.failed)
    | [], True => Then inside.world.now (now why =>
      let begun := { inside | world = { inside.world | now }, why }
      (well begun).orFails (failed { why, busy = inside.busy } begun.failed))

--| The pieces of `prog` from the middle of one, as [`Sql.piecesFrom`] has
--| them, each of which may fail. [`Sql.attempts`] begins here with a piece
--| that has done nothing.
def Sql.attemptsFrom (prog: () → {Sql db} a): Sql.Attempts.World db → Sql.Attempts db a :=
  handle prog() with
    | return answer => inside => Last inside.world.now answer
    | Sql.ask statement, resume =>
      .attempt
        (inside =>
          resume (Known inside.world.now inside.world.way) { inside |
            world = { inside.world | way = inside.world.way.asked }
          })
        (fault inside => resume (Broken fault.why) inside)
    | Sql.write write, resume =>
      .attempt
        (inside =>
          match write.apply inside.world.now with
            | Ok after => resume (Ok (Ok ())) { inside | world = { inside.world | now = after } }
            | Err clash => resume (Ok (Err clash)) inside)
        (fault inside => resume (Err fault.why) inside)
    | Sql.add add, resume =>
      .attempt
        (inside =>
          match add.onModel inside.world.way inside.world.now with
            | Ok saved => resume (Ok (Ok saved.fst)) { inside |
              world = { inside.world | now = saved.snd, way = inside.world.way.next }
            }
            | Err clash => resume (Ok (Err clash)) { inside | world = { inside.world | way = inside.world.way.next } })
        (fault inside => resume (Err fault.why) inside)
    | Sql.mark mark, resume => before =>
      match mark with
        | Begin _ =>
          before.attempt (inside => resume (Ok ()) { inside | world = inside.world.marked mark }) (fault inside =>
            resume (Err fault) inside)
        | Unmeant text => Stuck text
        | _ => resume (Ok ()) { before | world = before.world.marked mark }

--| `prog` cut into pieces that may each fail: its first piece, from the
--| state given, and told the reason given if it fails.
--|
--| A transaction has one place to fail, its beginning, and that stands for
--| all of them. Whatever goes wrong in it, a statement or the `COMMIT`,
--| [`Sql.transaction`] ends by failing, even if its body caught the
--| failure; and its body performs nothing but `Sql`, `Fail` and `Throw`,
--| so the program sees no more of it than that.
def Sql.attempts (way: Sql.Way) (prog: () → {Sql db} a): db → Text → Sql.Attempts db a := start why =>
  Sql.attemptsFrom prog { world = { now = start, kept = [], way }, used = False, why }

--| `rule` holds at every gap and, by `ends`, at the end, as for
--| [`Sql.Pieces.Keeps`]. If a failure is caught and the program goes on,
--| that is asked of what it does next, from any state that keeps `rule`.
--| `endsFailed` adds what is asked when it ends there. Of a program that is
--| `Stuck` nothing can be proved.
def Sql.Attempts.Keeps (attempts: Sql.Attempts db a) (rule: db → Prop)
    (ends: db → a → Prop) (endsFailed: Prop → a → Prop):
    Prop :=
  match attempts with
    | Last left answer => ends left answer
    | Then left rest => rule left ∧ ∀ (now: db) (why: Text) => rule now → (rest now why).Keeps rule ends endsFailed
    | OrEnds well answer => endsFailed (well.Keeps rule ends endsFailed) answer
    | OrGoesOn well rest =>
      well.Keeps rule ends endsFailed ∧ ∀ (now: db) (why: Text) => rule now → (rest now why).Keeps rule ends endsFailed
    | Stuck text => Sql.NeedsMeaning text

--| [`Sql.keeps`], and also if the database fails: `prog`, begun in the
--| state `start`, keeps `rule` whatever others do meanwhile, as long as
--| they keep it too, and whichever of its operations and transactions
--| fail. `why` is what it is told if the first one does.
--|
--| **A failure that ends the program asks nothing of the proof.** It left
--| the state it found, which keeps the rule, or the one the operation
--| would have left had it gone well, which is asked about anyway. So a
--| program that lets each `Fail` end it, or answers something and stops,
--| has the proof it has for `Sql.keeps`; only a gap's `now kept => …` is
--| `now why kept => …` here.
--|
--| Where the program catches a `Fail` and then uses the database again, the
--| proof gives a pair: the piece gone well, and `now why kept => …` for
--| what comes after the failure, from any state `now` that keeps the rule.
--| `now` may hold what the failed piece saved, or not, and that may change
--| again at any later gap.
--|
--| A `Fail` from the database caught inside a [`Sql.transaction`] asks
--| nothing: nothing of that transaction is saved, and it ends with a
--| `Fail` of its own. That is so of a read whose answer doesn't read too
--| ([`Sql.unreadable`]).
--|
--| **A transaction with a `busy`** ([`Sql.transaction`]) that fails ends in
--| one of two ways, a refusal or a `Fail`, and `way` says which. So its proof
--| splits on that where the transaction begins, after the two lines that open
--| it: `match said: way.busy.head with | None => … | Some True => … | Some
--| False => …`, each with the proof there is without `busy`.
--|
--| **The proof is of `rule` and of nothing else.** A program that saves
--| again after a failure may save twice, since the first may have been
--| saved. If the rule doesn't say "charged once", that it holds doesn't
--| either: a key that the second save would repeat is what prevents it.
--|
--| **Which to use.** Use this one for a program that catches a `Fail` from
--| the database outside a transaction and then uses the database again; for
--| any other, [`Sql.keeps`] is simpler and its proof is the same. What
--| both leave to trust is listed at [`Sql.mixedWithFailures`]. For both an
--| SQL text needs a meaning ([`Sql.NeedsMeaning`]).
--|
--| **A loop** over the database, some of whose turns may fail, is proved with
--| [`Sql.StepsThroughFailures.keeps`], if every operation keeps the rule by
--| itself.
--|
--| As for `Sql.keeps`, `prog` performs [`Sql`] only, and what is said of
--| another ability is said of the stand-in that handles it.
def Sql.keepsThroughFailures (rule: db → Prop) (start: db) (way: Sql.Way) (why: Text) (prog: () → {Sql db} a): Prop :=
  (Sql.attempts way prog start why).Keeps rule (left _ => rule left) (well _ => well)

--| [`Sql.keepsAnswering`], and also if the database fails: `holds` is true
--| of the answer with the state the last piece left. If that piece failed,
--| the state may be any that keeps the rule. So a failure that ends the
--| program does ask something: that `holds` is true of the answer given
--| then, in every such state. The proof is a pair, the piece gone well and
--| `left kept => …`.
--|
--| It is the stronger of the two: where [`Sql.keepsThroughFailures`] is asked
--| for, give a proof of this one with `.keeps` after it
--| ([`Sql.Attempts.Keeps.keeps`]).
def Sql.keepsAnsweringThroughFailures (rule: db → Prop) (holds: db → a → Prop) (start: db) (way: Sql.Way)
    (why: Text) (prog: () → {Sql db} a):
    Prop :=
  (Sql.attempts way prog start why).Keeps rule (left answer => rule left ∧ holds left answer) (well answer =>
    well ∧ ∀ (left: db) => rule left → holds left answer)

--| What a program does after a piece: it ends with an answer (`Over`), or
--| goes on from whatever state it finds (`Onwards`).
type Sql.Attempts.Next (db: Type) (a: Type) =
  | Over (answer: a)
  | Onwards (rest: db → Text → Sql.Attempts db a)

--| The first piece, gone well, from the state `now`: the state it leaves,
--| and what comes next. A piece that is `Stuck` does nothing and stays so:
--| what a database would do isn't known, and no program that keeps a rule
--| has one.
def Sql.Attempts.went (attempts: Sql.Attempts db a) (now: db): (db, Sql.Attempts.Next db a) := match attempts with
  | Last left answer => (left, Over answer)
  | Then left rest => (left, Onwards rest)
  | OrEnds well _ => well.went now
  | OrGoesOn well _ => well.went now
  | Stuck text => (now, Onwards (_ _ => Stuck text))

--| The first piece, failed: what comes next. `None` for a program that
--| ends without using the database, which has nothing to fail.
def Sql.Attempts.failed: (attempts: Sql.Attempts db a) → Option (Sql.Attempts.Next db a)
  | Last _ _ => None
  | Then _ _ => None
  | OrEnds _ answer => Some (Over answer)
  | OrGoesOn _ rest => Some (Onwards rest)
  | Stuck _ => None

--| What happens next in a mixture of requests whose database may fail
--| ([`Sql.mixedWithFailures`]). `Arrives`, `GoesOn` and `Stops` are as in
--| [`Sql.Turn`]. `Fails place why`: the piece that the request at `place`
--| does next fails, and the request is told `why`; the database is as it
--| was. `Lands place`: a piece that failed was saved after all, now; it is
--| the one at `place` among those that failed and haven't landed, the
--| latest first. So a write whose answer was lost may be there at once,
--| or after the request has done more, or never.
type Sql.Attempts.Turn (request: Type) =
  | Arrives (asked: request) (way: Sql.Way)
  | GoesOn (place: Nat)
  | Fails (place: Nat) (why: Text)
  | Lands (place: Nat)
  | Stops (place: Nat)

--| A request that isn't finished, and the piece it does next from the
--| state it finds, given the reason it is told if that fails.
type Sql.Attempts.Open (request: Type) (db: Type) (a: Type) = {
  asked: request,
  next: db → Text → Sql.Attempts db a
}

--| A service in the middle of its work: the database now, the requests not
--| finished (oldest first), the pieces that failed and may yet turn out to
--| be saved (latest first), and the requests answered (latest first).
type Sql.Attempts.Mixture (request: Type) (db: Type) (a: Type) = {
  now: db,
  open: List (Sql.Attempts.Open request db a),
  lost: List (db → Text → Sql.Attempts db a),
  answered: List (Sql.Mixture.Answered request db a)
}

--| The service after the request at `place`, which asked for `asked`, has
--| done a piece that left the state `now`, and is to do `on`.
def Sql.Attempts.Mixture.after (mixture: Sql.Attempts.Mixture request db a) (place: Nat) (asked: request)
    (now: db) (on: Sql.Attempts.Next db a):
    Sql.Attempts.Mixture request db a :=
  let earlier := mixture.open.take place
  let later := mixture.open.drop (place + 1)
  match on with
    | Over answer =>
      { mixture | now, open = earlier ++ later, answered = [{ asked, left = now, answer }, ..mixture.answered] }
    | Onwards rest => { mixture | now, open = earlier ++ [{ asked, next = rest }, ..later] }

--| The service after one more turn. `serve` is what it does for a request.
def Sql.Attempts.Mixture.turn (mixture: Sql.Attempts.Mixture request db a) (serve: request → () → {Sql db} a):
    (turn: Sql.Attempts.Turn request) → Sql.Attempts.Mixture request db a
  | Arrives asked way => { mixture | open = mixture.open ++ [{ asked, next = Sql.attempts way (serve asked) }] }
  | Stops place => { mixture | open = mixture.open.take place ++ mixture.open.drop (place + 1) }
  | GoesOn place =>
    match mixture.open.drop place with
      | [] => mixture
      | [{ asked, next }, .._] =>
        let (left, on) := (next mixture.now "").went mixture.now
        mixture.after place asked left on
  | Fails place why =>
    match mixture.open.drop place with
      | [] => mixture
      | [{ asked, next }, .._] =>
        match (next mixture.now why).failed with
          | None => mixture
          | Some on => { mixture | lost = [next, ..mixture.lost] }.after place asked mixture.now on
  | Lands place =>
    match mixture.lost.drop place with
      | [] => mixture
      | [piece, .._] => { mixture |
        now = ((piece mixture.now "").went mixture.now).fst,
        lost = mixture.lost.take place ++ mixture.lost.drop (place + 1)
      }

--| [`Sql.mixed`] with failures in it: a mixture of requests played on the
--| model, any of whose pieces may fail, and may be saved all the same, at
--| once or later.
--|
--| **What is trusted**, not proved, for a real service to behave as some
--| list of turns: what [`Sql.mixed`] takes on trust, and
--|
--| - that an operation or a transaction that failed was saved whole or not
--|   at all, and at most once. [`Sql.overPostgres`] never sends one again
--|   after an answer to its `COMMIT`, or to a lone write, was lost;
--| - that a transaction in which anything failed is seen from outside as
--|   one `Fail`, as if it had failed at its beginning. It is so by how
--|   `Sql.overPostgres` is written: a broken transaction answers everything
--|   with a failure, its `Commit` and `TakeBack` included. It is tested
--|   (Sql/OverPostgresTests.sw), not proved;
--| - that a piece which lands late does so as if the whole of it ran at
--|   that moment. That is PostgreSQL's promise about serializable
--|   transactions, taken to cover one whose `COMMIT` lost its answer;
--| - that what is read and written means what it says. Of the library's
--|   own queries and writes that is tested against PostgreSQL. Of a
--|   [`Sql.Meant`], and of a [`Sql.Reading`], [`Sql.Write`] or
--|   [`Sql.Add`] made by hand, it is the author's word.
--|
--| One kind of program is not covered, because it can tell the model from a
--| database: one that performs the operations of [`Sql`] itself and looks
--| at the [`Sql.Answer`] it is given, or that handles them itself and
--| keeps back an `Unmeant` ([`Sql.Mark`]).
def Sql.mixedWithFailures (serve: request → () → {Sql db} a) (start: db) (turns: List (Sql.Attempts.Turn request)):
    Sql.Attempts.Mixture request db a :=
  turns.foldLeft { now = start, open = [], lost = [], answered = [] } (mixture turn => mixture.turn serve turn)
