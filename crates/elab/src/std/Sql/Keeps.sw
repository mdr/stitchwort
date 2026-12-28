import Sql.Answer (Known)
import Sql.Mark (Begin, Unmeant)
import Sql.Pieces (Last, Then, Stuck)
import Sql.Turn (Arrives, GoesOn, Stops)
import Sql.Way (Kept)

--| What it means that a handler keeps a rule while other requests use the
--| same database.
--|
--| [`Sql.onModel`] answers a handler as if nobody else were there. That
--| is right for a handler that is one operation or one
--| [`Sql.transaction`]. Between two operations with no transaction round
--| them, another request can change the database, and the program can be
--| stopped. [`Sql.keeps`] is a statement about the same handler that
--| allows for both.
--|
--| It cuts what a handler does into *pieces*. A piece is one operation (a
--| `fetch` or a `save`) or one whole transaction, with the computing after
--| it. Within a piece nobody else touches the database; between two
--| pieces anybody may.
--|
--|   import Std (Fail, Sql)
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
--|   --| One operation, so one piece: the depot as it was, which keeps
--|   --| whatever rule it kept `before`.
--|   theorem namesKeeps ∀ (rule: Depot → Prop) (depot: Depot) (way: Sql.Way) (before: rule depot):
--|       Sql.keeps rule depot way (() => Fail.toResult (() => names)) :=
--|     before
--|
--|   def twice: {Sql Depot, Fail} (List Text, List Text) := (names, names)
--|
--|   --| Two pieces. The rule holds at the gap between them; then the depot
--|   --| is any `now` that keeps it, and the rule holds at the end.
--|   theorem twiceKeeps ∀ (rule: Depot → Prop) (depot: Depot) (way: Sql.Way) (before: rule depot):
--|       Sql.keeps rule depot way (() => Fail.toResult (() => twice)) :=
--|     (before, now kept => kept)
--|
--| That every request keeps the rule is about one request at a time.
--| [`Sql.everyMixtureKeeps`] is the step from there to a service: then the
--| rule holds after any mixture of requests, however their pieces fall
--| between one another.
-- docs/proposals/outside-a-transaction.md is the design (SW-8129).

--| What is left to prove where a program asks the model an SQL text that
--| has no meaning there ([`Sql.Checked.fetch`]). Nothing proves it: a
--| database would answer the text, so the model doesn't know what the
--| program does next. Give the text a meaning with
--| [`Sql.Checked.meaning`], `text.meaning (values way state => rows)`, and
--| fetch that instead.
type Sql.NeedsMeaning (text: Text): Prop

--| What a program does to the database from a given state, one piece at a
--| time. `Last left answer`: this piece leaves the state `left`, and the
--| program ends with `answer`. `Then left rest`: this piece leaves `left`,
--| and the program has more to do. `rest` takes the state the next piece
--| finds, which need not be `left`. `Stuck text`: in this piece the
--| program asked for `text`, which has no meaning on the model, so what it
--| does isn't known.
type Sql.Pieces (db: Type) (a: Type) =
  | Last (left: db) (answer: a)
  | Then (left: db) (rest: db → Sql.Pieces db a)
  | Stuck (text: Text)

--| A program inside a piece: the model as [`Sql.onModel`] holds it, and
--| whether the program has used the database yet.
type Sql.Pieces.World (db: Type) = { world: Sql.World db, used: Bool }

--| Does `step`, the next operation or the start of a transaction. If the
--| program has used the database already and no transaction is open, the
--| piece ends first, and `step` starts another, from whatever state it
--| finds.
def Sql.Pieces.World.next (inside: Sql.Pieces.World db) (step: Sql.Pieces.World db → Sql.Pieces db a):
    Sql.Pieces db a :=
  match inside.used, inside.world.kept with
    | True, [] => Then inside.world.now (now => step { inside | world = { inside.world | now } })
    | _, _ => step { inside | used = True }

--| The pieces of `prog` from the middle of one: what the program does next,
--| given the model as the piece has it. [`Sql.pieces`] begins here with a
--| piece that has done nothing.
def Sql.piecesFrom (prog: () → {Sql db} a): Sql.Pieces.World db → Sql.Pieces db a :=
  handle prog() with
    | return answer => inside => Last inside.world.now answer
    | Sql.ask statement, resume =>
      .next (inside =>
        resume (Known inside.world.now inside.world.way) { inside |
          world = { inside.world | way = inside.world.way.asked }
        })
    | Sql.write write, resume =>
      .next (inside =>
        match write.apply inside.world.now with
          | Ok after => resume (Ok (Ok ())) { inside | world = { inside.world | now = after } }
          | Err clash => resume (Ok (Err clash)) inside)
    | Sql.add add, resume =>
      .next (inside =>
        match add.onModel inside.world.way inside.world.now with
          | Ok saved => resume (Ok (Ok saved.fst)) { inside |
            world = { inside.world | now = saved.snd, way = inside.world.way.next }
          }
          | Err clash => resume (Ok (Err clash)) { inside | world = { inside.world | way = inside.world.way.next } })
    | Sql.mark mark, resume => inside =>
      match mark with
        | Begin _ => inside.next (inside => resume (Ok ()) { inside | world = inside.world.marked mark })
        | Unmeant text => Stuck text
        | _ => resume (Ok ()) { inside | world = inside.world.marked mark }

--| `prog` cut into pieces: its first piece, done from the state given.
--| Within a piece every operation is answered as [`Sql.onModel`] answers
--| it, `way` round (tested on programs, not proved of all). A program that
--| never uses the database is one piece that leaves the state as it was.
def Sql.pieces (way: Sql.Way) (prog: () → {Sql db} a): db → Sql.Pieces db a := start =>
  Sql.piecesFrom prog { world = { now = start, kept = [], way }, used = False }

--| The rule holds each time the program leaves the database to others, if
--| the others keep it: at every gap between two pieces the state left
--| keeps `rule`, and the next piece starts from *any* state that keeps it.
--| At the end, `ends` holds of the state left and the answer. Of a program
--| that is `Stuck` nothing can be proved.
def Sql.Pieces.Keeps (pieces: Sql.Pieces db a) (rule: db → Prop) (ends: db → a → Prop): Prop := match pieces with
  | Last left answer => ends left answer
  | Then left rest => rule left ∧ ∀ (now: db) => rule now → (rest now).Keeps rule ends
  | Stuck text => Sql.NeedsMeaning text

--| `prog`, begun in the state `start`, keeps `rule` whatever others do
--| meanwhile, as long as they keep it too. The rule holds:
--|
--| - when `prog` ends;
--| - at every gap, which is between two operations not in one
--|   [`Sql.transaction`]. So it holds too if the program is stopped there.
--|
--| After a gap the database may be anything that keeps the rule, so what
--| was read before the gap may no longer be so.
--|
--| For a `prog` that is one operation or one transaction there is no gap,
--| and this computes to what `rule (Sql.onModel start way prog).fst` does,
--| so the same proof serves for both. That holds of each program it was
--| tried on. That a program with nobody else about always comes to what
--| [`Sql.onModel`] gives is tested on programs, not proved of all.
--| For more, a proof gives a pair at each gap: that the rule holds there,
--| and a function from any later state that keeps it, `now kept => …`.
--| The gap comes with the program's next operation, not after its last: after the
--| last there is nothing left to do, and the proof is that the rule holds.
--| A program that loops over the database doesn't compute that far; one whose
--| every operation keeps the rule by itself, as every read does, is proved
--| with [`Sql.Steps.keeps`].
--| Where a handler decides in a transaction and does more after it, such as
--| calling another service, [`Sql.keepsThenCalling`] joins a proof of the
--| transaction to one of the rest.
--|
--| Stated for every `way`, it is about every number the database may make
--| for each of the program's adds, and every order in which it may give
--| the rows of each read, the same read twice included ([`Sql.Way`]).
--|
--| What `prog` answers is not looked at: [`Sql.keepsAnswering`] does that.
--|
--| **A `Fail` from the database is not looked at either.** The model never
--| gives one. A real database does when an operation or a transaction met
--| a conflict on each of its tries, and when the connection is lost (while
--| saving, nobody then knows whether it was saved). If `prog` catches that
--| `Fail` outside a transaction and then uses the database again, what it
--| does there is in no proof. Caught inside a transaction it does no harm:
--| then nothing of that transaction is saved, and it fails as a whole.
--|
--| **Which to use.** Use this one for a program that lets a `Fail` from the
--| database end it, or answers something and stops; for one that catches it
--| outside a transaction and goes on to use the database, use
--| [`Sql.keepsThroughFailures`].
--|
--| **An SQL text needs a meaning.** If `prog` can get to a
--| [`Sql.Checked.fetch`], the statement can't be proved: there the goal is
--| [`Sql.NeedsMeaning`] of the text. Give it one
--| ([`Sql.Checked.meaning`]).
--|
--| `prog` performs [`Sql`] only. Any other ability, such as another
--| service, is handled inside the statement by a stand-in, and the
--| statement is about that stand-in: one that always answers alike says
--| nothing of a program that asks twice.
def Sql.keeps (rule: db → Prop) (start: db) (way: Sql.Way) (prog: () → {Sql db} a): Prop :=
  (Sql.pieces way prog start).Keeps rule (left _ => rule left)

--| [`Sql.keeps`], and `holds` is true of the answer together with the state
--| the last piece left: "only this owner's parcels were shown", say, or
--| "the number answered is a job's". Nothing is said of the answer and a
--| later state: others may have changed it since.
--|
--| It is the stronger of the two: where [`Sql.keeps`] is asked for, give a proof
--| of this one with `.keeps` after it ([`Sql.Pieces.Keeps.keeps`]).
def Sql.keepsAnswering (rule: db → Prop) (holds: db → a → Prop) (start: db) (way: Sql.Way) (prog: () → {Sql db} a):
    Prop :=
  (Sql.pieces way prog start).Keeps rule (left answer => rule left ∧ holds left answer)

--| What came of a handler, for a statement about it: `Ok (Ok answer)` if it
--| answered, `Ok (Err refusal)` if it threw, `Err why` if it failed. It is
--| `Fail.toResult (() => Throw.toResult service)` and no more, so what a
--| statement says of the one it says of the other.
--|
--|     Sql.keeps Shop.Charged shop way (Sql.outcome (() => booked booking))
--|
--| [`Sql.keeps`], [`Sql.keepsAnswering`], [`Sql.onModel`] and their likes take
--| a program that performs [`Sql`] only, and a route's handler may refuse and
--| fail as well. `service` has the row of such a handler, whichever of the
--| three it performs, so a theorem about one handler is the proof of its
--| route ([`Http.Routes.everyRespond`]). For one that reads the clock there
--| is [`Sql.outcomeAt`], and for one that asks for random bytes
--| [`Sql.outcomeFrom`].
--|
--| `r` is the type of the handler's refusals. A handler that never throws
--| doesn't say what it is, so the statement does, with the type its route
--| refuses with: `Sql.outcome [r := ApiError] (() => allJobs ())`.
-- Its row is written out, with no `| e` for others: a handler that performs
-- less is then fitted to it as to a type written on a `let`. Fitted to a row
-- not known yet, it would be another program to `byComputing`.
@[
  auto.help "a handler that reads the clock is run at a time, `Sql.outcomeAt now (() => …)`; one that asks for random bytes on a source, `Sql.outcomeFrom source`; one that does both, `Sql.outcomeAtFrom now source`; one that calls another service, `Sql.outcomeCalling now answers`, and anything else is handled inside, round the handler"
]
def Sql.outcome (service: () → {Throw r, Fail, Sql db} a) (): {Sql db} Result (Result a r) Text :=
  Fail.toResult (() => Throw.toResult service)

--| [`Sql.outcome`] of a handler that reads the clock as well, on a clock that
--| has stopped at `at` ([`Clock.fixed`]). In a service where one handler reads
--| the clock every handler is run at a time. A theorem about one that doesn't
--| read it can stay as it is, with [`Sql.outcome`]: [`Sql.keepsWithClock`] turns
--| it into the one the service asks for.
@[
  auto.help "for a handler that asks for random bytes as well, `Sql.outcomeAtFrom now source (() => …)`; for one that calls another service, `Sql.outcomeCalling now answers`; for a service that never reads the clock, `Sql.outcome (() => …)`, and anything else is handled inside, round the handler"
]
def Sql.outcomeAt (at: Instant) (service: () → {Throw r, Fail, Clock, Sql db} a) ():
    {Sql db} Result (Result a r) Text :=
  Clock.fixed at (() => Fail.toResult (() => Throw.toResult service))

--| What happens next in a mixture of requests ([`Sql.mixed`]).
--| `Arrives asked way`: a request comes in, and has done nothing yet; the
--| model will answer it `way` round. `GoesOn place`: the request at
--| `place` among those not finished, counted from 0, the oldest first,
--| does its next piece. `Stops place`: that request is never heard of
--| again, whatever it had left to do. A `place` with no request changes
--| nothing.
--|
--| Each request has a `way` of its own, which has an order for each of its
--| reads and a number for each of its adds. So a statement about every list
--| of turns is about every order a database may give any read's rows in.
type Sql.Turn (request: Type) =
  | Arrives (asked: request) (way: Sql.Way)
  | GoesOn (place: Nat)
  | Stops (place: Nat)

--| A request that isn't finished, and the piece it does next from the
--| state it finds.
type Sql.Mixture.Open (request: Type) (db: Type) (a: Type) = {
  asked: request,
  next: db → Sql.Pieces db a
}

--| A finished request: its answer, and the state its last piece left.
type Sql.Mixture.Answered (request: Type) (db: Type) (a: Type) = {
  asked: request,
  left: db,
  answer: a
}

--| A service in the middle of its work: the database now, the requests not
--| finished (oldest first), and those answered (latest first).
type Sql.Mixture (request: Type) (db: Type) (a: Type) = {
  now: db,
  open: List (Sql.Mixture.Open request db a),
  answered: List (Sql.Mixture.Answered request db a)
}

--| The service after one more turn. `serve` is what it does for a request.
--| A request whose next piece asks for an SQL text with no meaning stays
--| where it is: what a database would answer isn't known, so the mixture
--| doesn't say what it does. No request that keeps a rule is one.
def Sql.Mixture.turn (mixture: Sql.Mixture request db a) (serve: request → () → {Sql db} a):
    (turn: Sql.Turn request) → Sql.Mixture request db a
  | Arrives asked way => { mixture | open = mixture.open ++ [{ asked, next = Sql.pieces way (serve asked) }] }
  | Stops place => { mixture | open = mixture.open.take place ++ mixture.open.drop (place + 1) }
  | GoesOn place =>
    match mixture.open.drop place with
      | [] => mixture
      | [{ asked, next }, ..later] =>
        let earlier := mixture.open.take place
        match next mixture.now with
          | Last left answer =>
            { now = left, open = earlier ++ later, answered = [{ asked, left, answer }, ..mixture.answered] }
          | Then left rest => { mixture | now = left, open = earlier ++ [{ asked, next = rest }, ..later] }
          | Stuck _ => mixture

--| A mixture of requests, played on the model: from the database `start`
--| and no requests, one turn after another. Each turn is one piece of one
--| request, so pieces never overlap, but between two pieces of one request
--| there may be any number of others'. `turns` says in which order: every
--| order of the pieces that keeps each request's own in the order it did
--| them is some list of turns.
--|
--| That real requests behave as some such list is trusted, not proved. It
--| has two halves. *The pieces run as if one at a time*: each is a
--| serializable transaction ([`Sql.overPostgres`]), and PostgreSQL
--| promises that those have the effect of "running them one at a time in
--| some order". *That order has each request's own pieces in the order it
--| did them*: PostgreSQL's documentation doesn't say so. It says that a
--| transaction sees the data committed before it began, so a later piece
--| does find what the request's earlier ones saved. The rest is our own
--| reasoning from how PostgreSQL finds conflicts, for one server; it is
--| not so of reads sent to a replica.
-- PostgreSQL's documentation, "Transaction Isolation" (transaction-iso.html):
-- the first quotation is the standard's definition, which it gives in the
-- introduction; "only sees data committed before the transaction began" is
-- said of Repeatable Read, and Serializable "works exactly the same" but for
-- its monitoring. How conflicts are found: README-SSI in PostgreSQL's source.
-- The reasoning is in docs/proposals/outside-a-transaction.md, §5.
def Sql.mixed (serve: request → () → {Sql db} a) (start: db) (turns: List (Sql.Turn request)):
    Sql.Mixture request db a :=
  turns.foldLeft { now = start, open = [], answered = [] } (mixture turn => mixture.turn serve turn)

--| How the mixture can end, one piece of one open request at a time, whichever
--| is next: a mixture for each order of the pieces. After `pieces` pieces it
--| stops, and what isn't finished is still among `open`.
def Sql.Mixture.ends (mixture: Sql.Mixture request db a) (serve: request → () → {Sql db} a):
    (pieces: Nat) → List (Sql.Mixture request db a)
  | Zero => [mixture]
  | Succ rest =>
    if mixture.open.isEmpty then [mixture]
    else (List.range 0 mixture.open.length).flatMap (place => (mixture.turn serve (GoesOn place)).ends serve rest)

--| Of the piece that made `after` of `mixture`: whether it ended its
--| request, if it left the database as it was, and `None` if not.
def Sql.Mixture.quiet [auto same: DecEq db] (mixture after: Sql.Mixture request db a): Option Bool :=
  if after.now == mixture.now then Some (after.open.length < mixture.open.length) else None

--| Whether the piece at `place` only repeats an order played elsewhere, as
--| [`Sql.Mixture.apart`] says: `before` is the piece before it and `quiet`
--| is of this one, `None` if it changed the database and else whether it
--| ended its request.
def Sql.Mixture.repeats: (before: Option (Nat, Bool)) → (place: Nat) → (quiet: Option Bool) → Bool
  | Some (earlier, ended), place, Some ends => place < earlier && !(ended && ends)
  | _, _, _ => False

--| [`Sql.Mixture.ends`] with the repeats left out. Two pieces next to one
--| another, of different requests, that both leave the database as they find
--| it (two reads, say) come to the very same mixture in either order, so
--| only one order is played: a piece that leaves it so isn't followed by
--| one of an older request that does too. Where both end their request both
--| orders are played, since `answered` tells them apart. A piece that
--| changes anything has every other piece before it and after it.
--|
--| `before` is the piece just done, if it left the database as it was: its
--| place then, and whether it ended its request. That nothing is lost is
--| proved: [`Sql.Mixture.memApart`].
def Sql.Mixture.apart [auto same: DecEq db] (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (before: Option (Nat, Bool)):
    (pieces: Nat) → List (Sql.Mixture request db a)
  | Zero => [mixture]
  | Succ rest =>
    if mixture.open.isEmpty then [mixture]
    else
      (List.range 0 mixture.open.length).flatMap (place =>
        let after := mixture.turn serve (GoesOn place)
        let quiet := mixture.quiet after
        if Sql.Mixture.repeats before place quiet then []
        else after.apart serve (quiet.map (ends => (place, ends))) rest)

--| The requests arriving, in the order given, each answered one of `ways`:
--| a list of turns for each choice of a way for every request.
def Sql.arrivals (ways: List Sql.Way): (requests: List request) → List (List (Sql.Turn request))
  | [] => [[]]
  | [asked, ..later] => [for way in ways, turns in Sql.arrivals ways later => [Arrives asked way, ..turns]]

--| What can come of these requests when they arrive at once, on the model: a
--| mixture for everything that the orders in which their pieces can fall
--| between one another can come to. A piece is one operation or one whole
--| [`Sql.transaction`]. So a test, with no proof, can find a write that
--| rests on what is no longer so:
--|
--|   import Std (Bool, Fail, List, Nat, Sql, Text, Throw)
--|
--|   @[sql]
--|   type Seat = { row: Nat, guest: Text }
--|
--|   type Hall = { seats: List Seat }
--|
--|   def Seats.table: Sql.Table Hall Seat := Sql.table .seats (key := .guest)
--|
--|   --| Seats a guest in a row that has one seat.
--|   def seat (row: Nat) (guest: Text): {Sql Hall, Fail, Throw Text} () := Sql.transaction (() =>
--|     if (Seats.table.all |> .whereIs (.row) row).any.fetch then Throw.throw "taken"
--|     else
--|       match (Seats.table.insert { row, guest }).save with
--|         | Ok _ => ()
--|         | Err _ => Throw.throw "seated")
--|
--|   def asked (guest: Text): () → {Sql Hall} Bool :=
--|     () => (Fail.toResult (() => Throw.toResult (() => seat 1 guest))) == Ok (Ok ())
--|
--|   test "two guests at once: one has the seat, whatever the order" :=
--|     (Sql.everyOrder asked { seats = [] } ["Ada", "Bob"]).all (after => after.now.seats.length == 1)
--|
--| Without the `Sql.transaction` that test fails. `serve` is what the service
--| does for a request, as for [`Sql.mixed`]; `answered` has each request with
--| its answer, the latest first.
--|
--| **Every order of the pieces, but only the ways you give.** A
--| [`Sql.Way`] says in which order a request's reads give their rows, and
--| which numbers its adds get. Each request is answered each of `ways`, in
--| every combination with the others'; if you give none, every request is
--| answered `way`, which is [`Sql.Way.Kept`] unless you say. So where the
--| order of rows matters, give both:
--|
--|     Sql.everyOrder asked hall ["Ada", "Bob"] (ways := [Kept, Reversed])
--|
--| Then Ada's reads may give a table's rows in one order and Bob's in the
--| other. Two requests that each take the first free seat they are shown
--| choose the same one while both are answered alike, and may choose two
--| when they aren't.
--|
--| Not tried is any way that isn't among `ways`. With `Kept` and
--| `Reversed` no read has a middle row first, and one request's reads all
--| go the same way round; for more, give ways with `orders` or `numbers` of
--| their own, such as `{ Kept | orders = [[1]] }`. A proof of
--| [`Sql.keeps`] is about every way. With `(ways := [])` nothing is played
--| and the list is empty, so a test that asks something of `.all` passes.
--|
--| Of the orders of the pieces none is left out ([`Sql.memEveryOrder`]),
--| though not every one is played. Where two requests' pieces come next to one
--| another and both leave the database as they find it (two reads, or a
--| write that is refused), either may be first: each finds the same
--| database, so each request goes on in the same way. One order is played,
--| not both. Whether a piece leaves the database as it was is seen by
--| comparing the two, so a piece that changes anything, or the last pieces
--| of two requests, whose order `answered` shows, are played in every order.
--|
--| Still, the orders can be many: two requests of 3 pieces have up to 20,
--| two of 5 up to 252, three of 3 up to 1680, all of them where every piece
--| is a write. Where each reads twice and then writes, two requests have 6
--| and three have 108. Each choice of `ways` plays them again: with
--| `[Kept, Reversed]` two requests of 3 writes are played 80 times (4
--| choices), and three of 3 are played 13,440 times (8 choices), which take
--| a second or two when a request does little else. If that is too long,
--| play fewer requests, or give one `way`. No more than `pieces` pieces are
--| done in all; a mixture with requests still `open` needed more.
--|
--| A model's type has the `DecEq` this asks for unless a field of it holds
--| functions; [`Sql.Mixture.ends`], which plays every order, asks for none.
def Sql.everyOrder [auto same: DecEq db] (serve: request → () → {Sql db} a) (start: db) (requests: List request)
    (way: Sql.Way := Kept) (ways: List Sql.Way := [way]) (pieces: Nat := 12):
    List (Sql.Mixture request db a) :=
  (Sql.arrivals ways requests).flatMap (arrived => (Sql.mixed serve start arrived).apart serve None pieces)
