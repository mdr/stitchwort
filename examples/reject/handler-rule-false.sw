-- expect-error: E-TYPE-MISMATCH
-- A wrong rule about a handler of two tests and a write, `Same`: the jobs are
-- as they were. The proof is by one law for each step, so each way of checking
-- it is tried, and the types of the laws differ only deep in the handler as it
-- runs under its abilities. A test (crates/driver/tests/proofs/rewrite.rs)
-- checks that it is refused in time. (SW-8584)
import Std (Bool, Fail, List, Nat, Result, Sql, Throw)

@[sql]
type Job = { id: Nat, pence: Nat }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def raise (id pence: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .pence pence] .id (Sql.is id)

--| Refuses a price that is one of two.
def raised (id pence: Nat) (): {Sql Shop, Fail, Throw Nat} () :=
  if pence == 1 then Throw.throw 1
  if pence == 2 then Throw.throw 2
  match (raise id pence).save with
    | Err _ => Throw.throw 0
    | Ok _ => ()

--| The jobs are as they were, which isn't so: a price is written.
def Same (first shop: Shop): Prop := shop.jobs = first.jobs

--| What is left of a transaction keeps the rule.
def Rest [r: Type] (rule: db → Prop) (closed: Sql.Closed) (start now: db)
    (way: Sql.Way) (rest: () → {Sql db, Fail, Throw r} a):
    Prop :=
  Sql.Within rule (left _ => rule left) closed start now way rest

theorem testing ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (asks: Bool) (ifSo ifNot: () → {Sql db, Fail, Throw r} a)
    (so: asks = True → Rest rule closed start now way ifSo)
    (no: asks = False → Rest rule closed start now way ifNot):
    Rest rule closed start now way (() => if asks then ifSo () else ifNot ()) :=
  match asks with
    | True => so byComputing
    | False => no byComputing

theorem saving ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (write: Sql.Write db) (rest: Result () Sql.Clash → {Sql db, Fail, Throw r} a)
    (refused: ∀ (clash: Sql.Clash) => Rest rule closed start now way (() => rest (Err clash)))
    (saved: ∀ (after: db) => write.apply now = Ok after → Rest rule closed start after way (() => rest (Ok ()))):
    Rest rule closed start now way (() => rest write.save) :=
  match ran: write.apply now with
    | Err clash => refused clash
    | Ok after => saved after ran

theorem raisedKeeps ∀ (first shop: Shop) (closed: Sql.Closed) (way: Sql.Way) (id pence: Nat)
    (before: Same first shop):
    Rest (left => Same first left) closed shop shop way (raised id pence) :=
  testing _ _ _ (_ => before) (_ =>
    testing _ _ _ (_ => before) (_ =>
      saving (raise id pence) _ (_ => before) (after done =>
        let is := (raise id pence).savedIs shop after done
        rewrite is then before)))
