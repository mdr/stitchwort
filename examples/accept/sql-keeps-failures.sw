-- `Sql.keepsThroughFailures`: a rule about a handler that catches the
-- database's `Fail` and goes on. Two handlers that do it soundly, one that
-- doesn't, and that one made safe by a transaction. `Sql.keeps`, which says
-- nothing of failures, is in sql-keeps.sw; the guide's chapter 15 is about a whole
-- service, and docs/proposals/outside-a-transaction.md the design.
import Std (Bool, DecEq, Fail, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Sql.Attempts.Turn (Arrives, GoesOn, Fails, Lands)
import Std.Sql.Way (Kept)

@[sql]
type Job = { id: Nat, bike: Text, done: Bool }

@[sql]
type Charge = { job: Nat, pence: Nat }

type Shop = { jobs: List Job, charges: List Charge }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .job)

def jobById (id: Nat): Sql.Query Shop Job := Jobs.table.all |> .whereIs (.id) id

--| Marks a job done and records its charge, both or neither.
def finish (id pence: Nat): Sql.Write Shop :=
  Jobs.table.set [Sql.to (.done) True] (.id) (Sql.is id) |> .then (Charges.table.insert { job = id, pence })

--| Every finished job has its charge. No constraint in a database says
--| this: it holds only if every write keeps it.
def Shop.Charged (shop: Shop): Prop := ∀ (j ∈ shop.jobs) => j.done = True → ∃ (c ∈ shop.charges) => c.job = j.id

--| The write keeps the rule in any shop that keeps it: the job it marks is the one it charges for.
theorem finishCharged ∀ (shop after: Shop) (id pence: Nat) (before: shop.Charged)
    (done: (finish id pence).apply shop = Ok after):
    after.Charged :=
  (rewrite (finish id pence).savedIs shop after done then
    (j member wasDone =>
      match List.memMapIf _ _ _ j member with
        | (old, _, Inl (isIt, same)) => (_, Inl byComputing, rewrite same then (Sql.isSound (.id) id old isIt).flipped)
        | (old, wasThere, Inr (_, same)) =>
          match before old wasThere (rewrite <- same then wasDone) with
            | (c, cMember, cIsIts) => (c, Inr cMember, rewrite same then cIsIts)))

def chargeFor (id: Nat): Sql.Query Shop Charge := Charges.table.all |> .whereIs (.job) id

--| Tells the caller to ask again later. After the failure it leaves the
--| database alone.
def askedAgain (id pence: Nat): {Sql Shop, Fail} Text := match Fail.toResult (() => (finish id pence).save) with
  | Ok (Ok _) => "finished"
  | Ok (Err _) => "it was finished before, or there is no such job"
  | Err _ => "try again in a minute"

--| The proof says nothing of the failure: it is the one for a `save` that
--| nobody catches.
theorem askedAgainKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id pence: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (() => Fail.toResult (() => askedAgain id pence)) :=
  match saved: (finish id pence).apply shop with
    | Ok after => finishCharged shop after id pence before saved
    | Err clash => before

--| When it answers "finished", the job has its charge. A failure has its
--| answer too, so here it has something to prove, the second of the pair:
--| what is asked of "try again in a minute", which is nothing.
theorem askedAgainTellsTrue ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id pence: Nat) (before: shop.Charged):
    Sql.keepsAnsweringThroughFailures Shop.Charged
      (left answer =>
        match answer with
          | Ok "finished" => ∃ (c ∈ left.charges) => c.job = id
          | _ => True)
      shop
      way
      why
      (() => Fail.toResult (() => askedAgain id pence)) :=
  (
    (match saved: (finish id pence).apply shop with
      | Ok after => (
        finishCharged shop after id pence before saved,
        rewrite (finish id pence).savedIs shop after saved then (_, Inl byComputing, byComputing)
      )
      | Err clash => (before, byComputing)),
    left kept => byComputing
  )

--| `askedAgainKeeps` again, from the proof that says more: one proof does
--| for both.
theorem askedAgainKeepsToo ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id pence: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (() => Fail.toResult (() => askedAgain id pence)) :=
  (askedAgainTellsTrue shop way why id pence before).keeps

--| If the write fails, looks whether it arrived, and if not does it once
--| more. The first may still arrive after that. Then the second is refused,
--| or the first is, because a job has one charge: that is what makes it
--| safe to send again.
@[allow "split-transaction"] -- a job has one charge, so a second write is refused: `finishedSurelyKeeps`
def finishedSurely (id pence: Nat): {Sql Shop, Fail} Text := match Fail.toResult (() => (finish id pence).save) with
  | Ok _ => "finished"
  | Err _ =>
    match (chargeFor id).first.fetch with
      | Some _ => "finished"
      | None =>
        match (finish id pence).save with
          | Ok _ => "finished"
          | Err _ => "it was finished before, or there is no such job"

--| A pair where the program goes on after the failure: the piece that goes
--| well, and then what the program does from whatever shop it finds, `now`,
--| that `kept` the rule. The look is a piece, so there is a gap after it. It
--| is answered `way.failed`, the way after a failure.
theorem finishedSurelyKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id pence: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (() => Fail.toResult (() => finishedSurely id pence)) :=
  (
    (match saved: (finish id pence).apply shop with
      | Ok after => finishCharged shop after id pence before saved
      | Err clash => before),
    now why kept =>
      match found: (chargeFor id).first.means way.failed now with
        | Some charge => kept
        | None => (
          kept,
          later whyLater keptLater =>
            match saved: (finish id pence).apply later with
              | Ok after => finishCharged later after id pence keptLater saved
              | Err clash => keptLater
        )
  )

def oneJob: Shop := { jobs = [{ id = 1, bike = "tandem", done = False }], charges = [] }

test "the write fails, the look finds nothing, the second is saved, and then the first arrives" :=
  let after := Sql.mixedWithFailures (id => () => Fail.toResult (() => finishedSurely id 40)) oneJob [
    Arrives 1 Kept,
    Fails 0 "the connection was lost",
    GoesOn 0,
    GoesOn 0,
    Lands 0
  ]
  after.now == { jobs = [{ id = 1, bike = "tandem", done = True }], charges = [{ job = 1, pence = 40 }] }
    ∧ after.answered.map .answer == [Ok "finished"]

--| WRONG: when the read fails it marks the job done and charges nothing.
--| With `Sql.keeps` this is proved, since there no read ever fails.
def careless (id: Nat): {Sql Shop, Fail} Text := match Fail.toResult (() => (jobById id).first.fetch) with
  | Ok _ => "looked"
  | Err _ =>
    let _ := (Jobs.table.set [Sql.to (.done) True] (.id) (Sql.is id)).save
    "marked done"

theorem oneJobCharged: oneJob.Charged := j member done =>
  match member with
    | Inl same => Void.impossible (Bool.falseNotTrue (rewrite <- same at done then done))
    | Inr none => Void.impossible none

--| It breaks the rule: the read fails, and the shop is then as it was.
theorem carelessBreaks: ¬(Sql.keepsThroughFailures Shop.Charged oneJob Kept "no answer" (() =>
      Fail.toResult (() => careless 1))) :=
  (_, onwards) => match onwards oneJob "" oneJobCharged _ (Inl byComputing) byComputing with | (_, none, _) => none

--| The same inside a transaction. When the database has failed in a
--| transaction, or gave rows that don't read, nothing of it is saved and it
--| ends in a `Fail`, whatever its body does next.
def carefully (id: Nat): {Sql Shop, Fail, Throw Text} Text := Sql.transaction (() => careless id)

theorem carefullyKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (() =>
      Fail.toResult (() => Throw.toResult (() => carefully id))) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before

--| [`carefully`] for a caller who is told apart a database that was only
--| busy: `way.busy` says which failure it was, and the statement, being for
--| every `way`, is of both.
def carefullyOrBusy (id: Nat): {Sql Shop, Fail, Throw Text} Text :=
  Sql.transaction (busy := (why: Text) => "busy: ${why}") (() => careless id)

theorem carefullyOrBusyKeeps ∀ (shop: Shop) (way: Sql.Way) (why: Text) (id: Nat) (before: shop.Charged):
    Sql.keepsThroughFailures Shop.Charged shop way why (Sql.outcome (() => carefullyOrBusy id)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match said: way.busy.head with
          | None => before
          | Some False => before
          | Some True => before

test "the way says whether a transaction that failed was only busy" :=
  let answers := (way: Sql.Way) =>
    let after :=
      Sql.mixedWithFailures (id => Sql.outcome (() => carefullyOrBusy id)) oneJob [Arrives 1 way, Fails 0 "met"]
    after.answered.map .answer
  answers { reversed = False, busy = [True] } == [Ok (Err "busy: met")] ∧ answers Kept == [Err "met"]
