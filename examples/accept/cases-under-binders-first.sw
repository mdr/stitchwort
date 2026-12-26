-- A goal with binders is taken under them where the splits before that ran
-- out: `sound` says something of the key of each table, and a split on every
-- one, kept or not, makes over 64 cases before `clash` is looked at, which is
-- all that `Leaves` waits for. One table more in a program's rule did this to
-- proofs that have nothing to do with it. (SW-8601)
import Std (List, Nat, Sql)
import Std.Sql.Clash (Missing)

@[sql]
type Owner = { id: Nat }

@[sql]
type Job = { id: Nat }

@[sql]
type Part = { id: Nat }

@[sql]
type Charge = { id: Nat }

@[sql]
type Order = { id: Nat }

@[sql]
type Visit = { id: Nat }

@[sql]
type Bill = { id: Nat }

type Shop = {
  owners: List Owner,
  jobs: List Job,
  parts: List Part,
  charges: List Charge,
  orders: List Order,
  visits: List Visit,
  bills: List Bill
}

def Owners.table: Sql.Table Shop Owner := Sql.table .owners (key := .id)
def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id)
def Parts.table: Sql.Table Shop Part := Sql.table .parts (key := .id)
def Charges.table: Sql.Table Shop Charge := Sql.table .charges (key := .id)
def Orders.table: Sql.Table Shop Order := Sql.table .orders (key := .id)
def Visits.table: Sql.Table Shop Visit := Sql.table .visits (key := .id)
def Bills.table: Sql.Table Shop Bill := Sql.table .bills (key := .id)

--| A rule that names every table.
def Declared (shop: Shop): Prop :=
  Owners.table.Enforced shop
    ∧ Jobs.table.Enforced shop
    ∧ Parts.table.Enforced shop
    ∧ Charges.table.Enforced shop
    ∧ Orders.table.Enforced shop
    ∧ Visits.table.Enforced shop
    ∧ Bills.table.Enforced shop

--| What a refused write leaves: the rule, whatever the refusal says.
type Sound (shop: Shop): Prop = { declared: Declared shop }

--| What a refused write leaves: the rule, whatever the refusal says.
def Leaves (clash: Sql.Clash) (rule: Prop): Prop := match clash with
  | Missing _ _ _ => rule
  | _ => rule

def Refuses (rule: Prop): Prop := ∀ (clash: Sql.Clash) => Leaves clash rule

theorem refuses ∀ (shop: Shop) (sound: Sound shop): Refuses (Sound shop) := cases then sound
