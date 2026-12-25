-- expect-error: E-UNSOLVED
-- `r` is only in the refusals the handler may throw and in the result, and this
-- handler never throws: the note says so, and what to write.
import Std (Fail, List, Nat, Sql, Text)

@[sql]
type Loan = { id: Nat, days: Nat }

type Shed = { loans: List Loan }

def Loans.table: Sql.Table Shed Loan := Sql.table .loans (key := .id)

def allLoans (): {Sql Shed, Fail} List Loan := Loans.table.all.fetch

theorem allLoansKeeps ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome (() => allLoans ())) :=
  before

-- As the note says.
theorem allLoansKeepsGiven ∀ (rule: Shed → Prop) (shed: Shed) (way: Sql.Way) (before: rule shed):
    Sql.keeps rule shed way (Sql.outcome [r := Text] (() => allLoans ())) :=
  before
