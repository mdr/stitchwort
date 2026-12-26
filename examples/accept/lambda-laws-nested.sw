-- A handler proved by one law for each of its steps, each given the proof of
-- what comes after it in a lambda. A law says what the lambda proves only once
-- it is compared with the goal, so `kept` fails in the innermost, tried where it
-- is. That fails the lambdas around it at once, and the outermost is checked
-- again with the goal known. If each were held for its own law instead, the
-- innermost would be checked twice for every law around it. A test
-- (crates/driver/tests/proofs/rewrite.rs) checks this file in few steps.
import Std (Bool, Fail, Int, List, Nat, Result, Sql, Throw)

@[sql]
type Job = { id: Nat, pence: Nat }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def raise (id pence: Nat): Sql.Write Shop := Jobs.table.set [Sql.to .pence pence] .id (Sql.is id)

--| What the jobs of one price cost together.
def atPrice (pence: Nat): Sql.One Shop Int :=
  Jobs.table.all |> .whereIs .pence pence |> .total (Sql.the .pence).sumOrZero

--| Raises a job's price, unless the jobs of a low price cost too much.
@[allow "split-transaction"] -- one user, for the example
def raised (id pence: Nat) (): {Sql Shop, Fail, Throw Nat} () :=
  if (atPrice 1).fetch > 1 then Throw.throw 1
  if (atPrice 2).fetch > 2 then Throw.throw 2
  if (atPrice 3).fetch > 3 then Throw.throw 3
  match (raise id pence).save with
    | Err _ => Throw.throw 0
    | Ok _ => ()

--| No job costs more than `most`.
type Within (most: Nat) (shop: Shop): Prop = {
  each: ∀ (job ∈ shop.jobs) => job.pence ≤ most
}

--| What is left of a transaction keeps the rule.
def Rest [r: Type] (rule: db → Prop) (closed: Sql.Closed) (start now: db)
    (way: Sql.Way) (rest: () → {Sql db, Fail, Throw r} a):
    Prop :=
  Sql.Within rule (left _ => rule left) closed start now way rest

--| It asks for a total.
theorem totalling ∀ [db t a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (one: Sql.One db t) (rest: t → {Sql db, Fail, Throw r} a)
    (each: ∀ (found: t) => one.value now = found → Rest rule closed start now way.asked (() => rest found)):
    Rest rule closed start now way (() => rest one.fetch) :=
  each (one.value now) byComputing

--| It goes one way or the other on a test.
theorem testing ∀ [db a r: Type] [rule: db → Prop] [closed: Sql.Closed] [start now: db] [way: Sql.Way]
    (asks: Bool) (ifSo ifNot: () → {Sql db, Fail, Throw r} a)
    (so: asks = True → Rest rule closed start now way ifSo)
    (no: asks = False → Rest rule closed start now way ifNot):
    Rest rule closed start now way (() => if asks then ifSo () else ifNot ()) :=
  match asks with
    | True => so byComputing
    | False => no byComputing

theorem raisedKeeps ∀ (most: Nat) (closed: Sql.Closed) (shop: Shop) (way: Sql.Way) (id pence: Nat)
    (kept: Within most shop)
    (keeps: ∀ (after: Shop) => (raise id pence).apply shop = Ok after → Within most after):
    Rest (left => Within most left) closed shop shop way (raised id pence) :=
  totalling (atPrice 1) _ (_ _ =>
    testing _ _ _ (_ => kept) (_ =>
      totalling (atPrice 2) _ (_ _ =>
        testing _ _ _ (_ => kept) (_ =>
          totalling (atPrice 3) _ (_ _ =>
            testing _ _ _ (_ => kept) (_ =>
              match saved: (raise id pence).apply shop with
                | Err _ => kept
                | Ok after => keeps after saved))))))
