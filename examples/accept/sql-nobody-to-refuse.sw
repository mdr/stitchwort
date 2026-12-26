-- A program that works through a queue has no caller to refuse. Its transactions refuse nothing: a function
-- leaves the refusal's type open (`Throw r`), or `Throw.never` takes the `Throw` away. The laws for proofs
-- step by step (`Sql.Steps`) are about both.
import Std (Bool, Fail, List, Nat, Option, Result, Spelling, Sql, Text, Throw)
import Std.Sql.Way (Kept)

type State = | Waiting | Asked | Paid

def State.spelling: Spelling State :=
  Spelling.of (match
    | Waiting => "waiting"
    | Asked => "asked"
    | Paid => "paid")

instance State.stored: Sql.Stored State := State.spelling.stored

@[sql]
type Job = { id: Nat, pence: Nat, state: State }

type Shop = { jobs: List Job }

def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)

def waiting: Sql.Ordered Shop Job Job := Jobs.table.all |> .whereIs .state Waiting |> .orderBy .id

--| Marks the first job that waits as asked for, just before somebody is asked.
def claim (): {Sql Shop, Fail, Throw r} Option Job := Sql.transaction (() =>
  let Some job := waiting.first.fetch else None
  match (Jobs.table.set [Sql.to .state Asked] .id (Sql.is job.id)).save with
    | Ok _ => Some job
    | Err clash => Fail.fail "${clash}")

--| Writes down that a job is paid, unless it is known.
def settle (id: Nat): {Sql Shop, Fail, Throw r} () := Sql.transaction (() =>
  match (Jobs.table.all |> .whereIs .id id).first.fetch with
    | None => ()
    | Some job =>
      if job.state == Paid then ()
      else
        match (Jobs.table.set [Sql.to .state Paid] .id (Sql.is id)).save with
          | Ok _ => ()
          | Err clash => Fail.fail "${clash}")

--| Two transactions, and between them the call to whoever takes the money, `ask`.
def work (ask: Job → Bool): {Sql Shop, Fail, Throw r} Option Nat := match claim () with
  | None => None
  | Some job =>
    if ask job then settle job.id
    Some job.id

--| What the program runs: here nothing can throw any more, and a failure is left for the next round.
def round (ask: Job → Bool): {Sql Shop} Result (Option Nat) Text := Fail.toResult (() => Throw.never (() => work ask))

--| How many wait. `Throw.never` round its one transaction, so that its type says that it only reads and may fail.
def howMany (): {Sql Shop, Fail} Nat := Throw.never (() => Sql.transaction (() => waiting.fetch.length))

def shop: Shop := { jobs = [{ id = 1, pence = 500, state = Paid }, { id = 2, pence = 700, state = Waiting }] }

test "the one that waits is paid, and then none waits" :=
  let (after, did) := Sql.onModel shop Kept (() => (round (_ => True), round (_ => True), Fail.toResult howMany))
  after.jobs.map (.state) == [Paid, Paid] ∧ did == (Ok (Some 2), Ok None, Ok 0)

--| No job is for nothing.
def Shop.Priced (shop: Shop): Prop := ∀ (job ∈ shop.jobs) => 1 ≤ job.pence

--| A change of state keeps the rule.
theorem setKeeps ∀ (shop after: Shop) (id: Nat) (state: State) (before: shop.Priced)
    (done: (Jobs.table.set [Sql.to .state state] .id (Sql.is id)).apply shop = Ok after):
    after.Priced :=
  rewrite (Jobs.table.set [Sql.to .state state] .id (Sql.is id)).savedIs shop after done then
    (job member =>
      match List.memMapIf _ _ _ job member with
        | (old, there, Inl (_, same)) => rewrite same then before old there
        | (old, there, Inr (_, same)) => rewrite same then before old there)

theorem claimSteps ∀ [r: Type]: Sql.Steps [r := r] Shop.Priced (() => claim ()) :=
  Sql.Steps.transaction (now way before =>
    match waiting.first.means way now with
      | None => byComputing
      | Some job => now before =>
        match saved: (Jobs.table.set [Sql.to .state Asked] .id (Sql.is job.id)).apply now with
          | Ok after => (setKeeps now after job.id Asked before saved, byComputing)
          | Err _ => _ => byComputing)

theorem settleSteps ∀ [r: Type] (id: Nat): Sql.Steps [r := r] Shop.Priced (() => settle id) :=
  Sql.Steps.transaction (now way before =>
    match (Jobs.table.all |> .whereIs .id id).first.means way now with
      | None => byComputing
      | Some job =>
        match job.state == Paid with
          | True => byComputing
          | False => now before =>
            match saved: (Jobs.table.set [Sql.to .state Paid] .id (Sql.is id)).apply now with
              | Ok after => (setKeeps now after id Paid before saved, byComputing)
              | Err _ => _ => byComputing)

theorem workSteps ∀ [r: Type] (ask: Job → Bool): Sql.Steps [r := r] Shop.Priced (() => work ask) :=
  Sql.Steps.bind claimSteps (match
    | None => byComputing
    | Some job =>
      match ask job with
        | True => Sql.Steps.bind (settleSteps job.id) (_ => byComputing)
        | False => byComputing)

--| The rule for one written with `Throw.never`.
theorem howManySteps ∀ [r: Type]: Sql.Steps [r := r] Shop.Priced (() => howMany ()) :=
  Sql.Steps.never (Sql.Steps.transaction (now way before => byComputing))

--| And so a round keeps the rule, whatever is answered and whoever else uses the shop at the same time.
theorem roundKeeps ∀ (shop: Shop) (way: Sql.Way) (ask: Job → Bool) (before: shop.Priced):
    Sql.keeps Shop.Priced shop way (Sql.outcome [r := Text] (() => work ask)) :=
  (workSteps ask).keeps before
