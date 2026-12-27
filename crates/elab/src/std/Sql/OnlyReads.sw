-- A handler that only reads keeps every rule. That it only reads is one line,
-- however it branches. A file of its own, so that only the proofs that use it
-- load it.
namespace Sql
import Effect.AlwaysTreeOf (AlwaysCall)
import Sql.Answer (Known, Broken)
import Sql.Mark (Begin, Unmeant)

--| Whatever `service` does to the database keeps any rule there is, step by
--| step ([`Sql.Steps`]): it changes nothing. [`Sql.OnlyReads.keeps`] is what it
--| is for: such a handler keeps the rule a proof is about. For a handler that
--| reads the clock there is [`Sql.OnlyReadsWithClock`].
--|
--| The proof is one of three lines, by where the handler has its transaction:
--|
--| - `rule => cases`, when it has none;
--| - `rule => cases then Sql.Steps.transaction cases`, when the transaction is
--|   the last thing it does;
--| - `rule => cases then Sql.Steps.transactionThen cases (found => cases)`, when
--|   it goes on with what the transaction answered.
--|
--| The first `cases` follows the handler past every read and to each place where
--| it branches, until it comes to the transaction. The second does the same
--| inside it, and the last with what comes after, whatever `found` is. So
--| nothing is said of what is read, nor of the branches. With a second
--| transaction, what comes after has a line of its own in place of the last
--| `cases`; and in place of the second, `(othersRead id rule)` uses another
--| handler's `Sql.OnlyReads`.
--|
--|   import Std (Fail, List, Sql, Text, Throw)
--|
--|   @[sql]
--|   type Courier = { id: Nat, name: Text }
--|
--|   type Depot = { couriers: List Courier }
--|
--|   def Couriers.table: Sql.Table Depot Courier := Sql.table .couriers (key := .id)
--|
--|   def nameOf (id: Nat): {Sql Depot, Fail, Throw Text} Text := Sql.transaction (() =>
--|     match (Couriers.table.all |> .whereIs .id id).first.fetch with
--|       | None => Throw.throw "none of ${Couriers.table.all.fetch.length} has that number"
--|       | Some courier => courier.name)
--|
--|   theorem nameOfReads ∀ (id: Nat): Sql.OnlyReads (() => nameOf id) :=
--|     rule => cases then Sql.Steps.transaction cases
--|
--|   theorem nameOfKeeps ∀ (rule: Depot → Prop) (depot: Depot) (way: Sql.Way) (id: Nat) (before: rule depot):
--|       Sql.keeps rule depot way (Sql.outcome (() => nameOf id)) :=
--|     (nameOfReads id).keeps before
--|
--| Make it a theorem of its own, as here, with what the handler is given and
--| nothing more. Inside a proof that already has the rule in hand, `cases` would
--| take the rule apart too, which can cost more than the handler does.
--|
--| `cases` doesn't go round a loop that asks the database at each turn: there
--| write the loop's law, such as [`Sql.Steps.flatMapThen`].
--|
--| No handler that writes is proved like this. `cases` then stops at a part
--| `rule …` of the database as a write leaves it, which shows the write, and
--| the case it is in shows the way there. Such a handler keeps some rules and
--| not others, so state [`Sql.keeps`] of the one you have, and its proof says
--| why each write keeps that rule: `(rewrite write.savedIs … then …)`, as in
--| chapter 15 of the guide.
def Sql.OnlyReads (service: () → {Throw r, Fail, Sql db} a): Prop := ∀ (rule: db → Prop) => Sql.Steps rule service

--| [`Sql.OnlyReads`] for a handler that may read the clock as well. Its three
--| lines are the same with [`Sql.StepsWithClock.transaction`] and
--| [`Sql.StepsWithClock.transactionThen`].
def Sql.OnlyReadsWithClock (service: () → {Throw r, Fail, Clock, Sql db} a): Prop :=
  ∀ (rule: db → Prop) => Sql.StepsWithClock rule service

--| A handler that only reads keeps every rule, whatever other requests do
--| meanwhile: `(nameOfReads id).keeps before`.
theorem Sql.OnlyReads.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way] [service: () → {Throw r, Fail, Sql db} a]
    (reads: Sql.OnlyReads service) (before: rule start):
    Sql.keeps rule start way (Sql.outcome service) :=
  Sql.Steps.keeps (reads rule) before

--| [`Sql.OnlyReads.keeps`] for a handler that may read the clock, run at one
--| moment.
theorem Sql.OnlyReadsWithClock.keeps ∀ [rule: db → Prop] [start: db] [way: Sql.Way]
    [at: Instant] [service: () → {Throw r, Fail, Clock, Sql db} a]
    (reads: Sql.OnlyReadsWithClock service) (before: rule start):
    Sql.keeps rule start way (Sql.outcomeAt at service) :=
  Sql.StepsWithClock.keeps (reads rule) before

--| A transaction, and what the handler does with its answer, each keeping the
--| rule: [`Sql.Steps.transaction`] where the transaction is not the last thing.
--| One that keeps the rule only because of what it counted goes with
--| [`Sql.keepsThenSteps`], or [`Sql.keepsThenCalling`] if a call comes after it.
--| What comes after is proved for any answer, so the proof doesn't grow with the
--| ways the transaction can end.
theorem Sql.Steps.transactionThen ∀ [failing: Bool] [rule: db → Prop] [busy: Text → {Fail} r]
    [body: () → {Sql db, Fail, Throw r} a] [next: a → {Sql db, Fail, Throw r} c]
    (steps: Sql.Stepping.Steps failing rule body)
    (after: ∀ (x: a) => Sql.Stepping.Steps failing rule (() => next x)):
    Sql.Stepping.Steps failing rule (() => next (Sql.transaction (busy := busy) body)) :=
  Sql.Steps.bind [first := () => Sql.transaction (busy := busy) body] (Sql.Steps.transaction steps) after

--| [`Sql.Steps.transactionThen`] where what comes after may read the clock.
theorem Sql.StepsWithClock.transactionThen ∀ [failing: Bool] [rule: db → Prop] [busy: Text → {Fail} r]
    [body: () → {Sql db, Fail, Throw r} a] [next: a → {Sql db, Fail, Clock, Throw r} c]
    (steps: Sql.Stepping.Steps failing rule body)
    (after: ∀ (x: a) => Sql.Stepping.StepsWithClock failing rule (() => next x)):
    Sql.Stepping.StepsWithClock failing rule (() => next (Sql.transaction (busy := busy) body)) :=
  Sql.StepsWithClock.bind
    [first := () => Sql.transaction (busy := busy) body]
    (Sql.StepsWithClock.transaction steps)
    after

--| A program that doesn't read the clock, where one that may is wanted:
--| [`Sql.Steps.withClock`], for a program followed as far as `tree`.
theorem Sql.Steps.withClockFrom ∀ (failing: Bool) (rule: db → Prop) (prog: () → {Sql db, Fail, Throw r} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ()))
    (first: Sql.Stepping.Steps failing rule prog):
    Sql.Stepping.StepsWithClock failing rule (() => prog ()) :=
  match reify prog with
    | return x => byComputing
    | Fail.stop _, _ => .impossible
    | Throw.raise _, _ => .impossible
    | Sql.ask _, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              Sql.Steps.withClockFrom failing rule
                (() => k (Known now way))
                (later (Known now way))
                (first now way kept))
            (why was => Sql.Steps.withClockFrom failing rule (() => k (Broken why)) (later (Broken why)) was)
    | Sql.write write, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now kept =>
              let was := first now kept
              match write.apply now with
                | Ok _ =>
                  (was.left, Sql.Steps.withClockFrom failing rule (() => k (Ok (Ok ()))) (later (Ok (Ok ()))) was.right)
                | Err clash =>
                  Sql.Steps.withClockFrom failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.withClockFrom failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.add add, k =>
      match tree with
        | AlwaysCall later =>
          Sql.Stepping.asksOf failing first
            (first now way kept =>
              let was := first now way kept
              match add.onModel way now with
                | Ok (key, _) => (
                  was.left,
                  Sql.Steps.withClockFrom failing rule (() => k (Ok (Ok key))) (later (Ok (Ok key))) was.right
                )
                | Err clash =>
                  Sql.Steps.withClockFrom failing rule (() => k (Ok (Err clash))) (later (Ok (Err clash))) was)
            (why was => Sql.Steps.withClockFrom failing rule (() => k (Err why)) (later (Err why)) was)
    | Sql.mark mark, k =>
      match tree with
        | AlwaysCall later =>
          match mark with
            | Unmeant _ => first
            | Begin _ =>
              Sql.Stepping.asksOf failing first
                (first => Sql.Steps.withClockFrom failing rule (() => k (Ok ())) (later (Ok ())) first)
                (why was => Sql.Steps.withClockFrom failing rule (() => k (Err why)) (later (Err why)) was)
            | _ => Sql.Steps.withClockFrom failing rule (() => k (Ok ())) (later (Ok ())) first

--| What keeps the rule step by step does so in a service that may read the clock.
theorem Sql.Steps.withClock ∀ [failing: Bool] [rule: db → Prop] [prog: () → {Sql db, Fail, Throw r} a]
    (steps: Sql.Stepping.Steps failing rule prog):
    Sql.Stepping.StepsWithClock failing rule (() => prog ()) :=
  Sql.Steps.withClockFrom failing rule prog
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    steps

--| `prog` in the row of a program that reads the clock as well.
def Sql.Stepping.toldTime (prog: () → {Sql db, Fail, Throw r} a) (): {Clock, Sql db, Fail, Throw r} a := prog ()

--| A program that never refuses, moved by way of the row of one that may.
theorem Sql.Stepping.toldTimeSame ∀ [r: Type] (prog: () → {Sql db, Fail} a):
    Sql.Stepping.toldTime [r := r] (() => prog ()) () = prog () :=
  Effect.passesInto (Sql.Stepping.toldTime [r := r]) cases

--| [`Sql.Steps.withClock`] for a program that never refuses, whose own type is
--| `{Sql db, Fail}`. The laws about loops don't fit such a program (see
--| [`Sql.Steps`]).
theorem Sql.StepsWithClock.onlySql ∀ [r: Type] [failing: Bool] [rule: db → Prop] [prog: () → {Sql db, Fail} a]
    (steps: Sql.Stepping.Steps [r := r] failing rule (() => prog ())):
    Sql.Stepping.StepsWithClock [r := r] failing rule (() => prog ()) :=
  rewrite <- Sql.Stepping.toldTimeSame [r := r] prog then Sql.Steps.withClock steps

--| A handler that only reads, and doesn't read the clock, in a service that does:
--| `(nameOfReads id).withClock.keeps before`.
theorem Sql.OnlyReads.withClock ∀ [service: () → {Throw r, Fail, Sql db} a]
    (reads: Sql.OnlyReads service):
    Sql.OnlyReadsWithClock (() => service ()) :=
  rule => Sql.Steps.withClock (reads rule)
