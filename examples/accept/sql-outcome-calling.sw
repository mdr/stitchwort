-- What comes of a handler that calls another service, `Sql.outcomeCalling`,
-- where a proof meets a handler it doesn't know. Its type says which abilities
-- the handler has, so a handler of fewer (`carried`) and one written round an
-- unknown rest (`onward`) are the same program on both sides. Written with
-- `Client.given`, which is about any abilities, both are refused: the handler
-- is then moved from one order of its abilities to another, twice on one side
-- and once on the other, and an unknown handler can't be computed through that.
-- (SW-8769)
import Std (Clock, Fail, Instant, Nat, Result, Sql, Throw)
import Std.Http (Client)

--| A proof about a handler that calls nobody, carried into the row of one that does, is of the same handler written
--| there in place.
theorem carried ∀ [db: Type] [rule: db → Prop] (state: db) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (handler: () → {Sql db, Fail, Throw Nat} Nat)
    (steps: Sql.Steps rule handler) (before: rule state):
    Sql.keeps rule state way (Sql.outcomeCalling now answers (() => handler ())) :=
  (Sql.StepsCalling.noCallsOrClock steps).keeps before

--| A handler followed past its first add, with the rest unknown.
theorem onward ∀ [db b: Type] [rule: db → Prop] (state after: db) (way: Sql.Way) (add: Sql.Add db) (now: Instant)
    (answers: Client.Answers) (next: Nat → {Client, Sql db, Fail, Throw Nat} b) (id: Nat)
    (ran: add.onModel way state = Ok (id, after))
    (goesOn: (Sql.piecesFrom (Sql.outcomeCalling now answers (() => next id)) {
      world = { now = after, kept = [], way = way.next },
      used = True
    }).Keeps rule
      (left _ => rule left)):
    Sql.keeps rule state way
      (Sql.outcomeCalling now answers (() =>
        match add.save with
          | Ok id => next id
          | Err _ => Fail.fail "no")) :=
  rewrite ran then goesOn
