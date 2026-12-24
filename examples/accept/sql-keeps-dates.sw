-- A rule about a handler whose queries compare days and moments. Each
-- comparison holds the test of whether a column can hold the value, and
-- `rewrite` computes the handler for an unknown `day`, so that test must stay
-- small: said of the day's year, it wrote the calendar out at each use and the
-- `rewrite` ran out of its budget (SW-8297).
import Std (Bool, Date, Fail, Instant, List, Nat, Sql, Text, Throw)

@[sql]
type Loan = { id: Nat, ends: Date, lent: Instant }

type Shed = { loans: List Loan }

def Loans.table: Sql.Table Shed Loan := Sql.table .loans (key := .id)

def endingFrom (day: Date): {Sql Shed, Fail, Throw Text} Bool :=
  Sql.transaction (() => (Loans.table.all |> .where .ends (Sql.atLeast day)).any.fetch)

theorem endingFromKeeps ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (day: Date) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome (() => endingFrom day)) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before

def lentBetween (first last: Instant): {Sql Shed, Fail, Throw Text} Bool := Sql.transaction (() =>
  (Loans.table.all |> .where .lent (Sql.atLeast first) |> .where .lent (Sql.lessThan last)).any.fetch)

theorem lentBetweenKeeps ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (first last: Instant) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome (() => lentBetween first last)) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before

def lentOn (day: Date): {Sql Shed, Fail, Throw Text} Bool :=
  Sql.transaction (() => (Loans.table.all |> .whereThat ((Sql.dayOf (.lent)).passes (Sql.is day))).any.fetch)

theorem lentOnKeeps ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (day: Date) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome (() => lentOn day)) :=
  match Sql.Closed.aroundIs with | Witness closed same => rewrite same then before
