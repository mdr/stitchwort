-- What a query that found nothing says of the table: `notAny`, `noneFound`
-- and the laws that lead to it, with tests on days, on a column that may be
-- null and on another table.
import Std (Bool, Date, List, Nat, Option, Ord, Sql, Void)

@[sql]
type Loan = {
  id: Nat,
  tool: Nat,
  starts: Date,
  ends: Date,
  returned: Option Date
}

@[sql]
type Fine = { loan: Nat, pence: Nat }

type Shed = { loans: List Loan, fines: List Fine }

def Shed.fineOf: Sql.Link Shed Fine Loan := Sql.link .fines .loan (to := .loans) (key := .id)

def Loans.table: Sql.Table Shed Loan := Sql.table .loans (key := .id) |> .withMade .id |> .referredToBy Shed.fineOf

def Fines.table: Sql.Table Shed Fine := Sql.table .fines (key := .loan) |> .refersBy Shed.fineOf

--| The open loans of a tool that share a day with `starts` to `ends`.
def overlapping (tool: Nat) (starts ends: Date): Sql.Query Shed Loan :=
  Loans.table.all
    |> .whereIs .tool tool
    |> .where .returned Sql.isNull
    |> .where .starts (Sql.atMost ends)
    |> .where .ends (Sql.atLeast starts)

--| From `any`: a loan the query didn't find shares no day with those asked for.
theorem notFoundApart ∀ (shed: Shed) (tool: Nat) (starts ends: Date) (loan: Loan)
    (none: (overlapping tool starts ends).any.value shed = False)
    (member: loan ∈ shed.loans)
    (same: loan.tool = tool)
    (open: loan.returned = None):
    loan.ends < starts ∨ ends < loan.starts :=
  match Ord.lessOrLe loan.ends starts, Ord.lessOrLe ends loan.starts with
    | Inl before, _ => Inl before
    | _, Inl after => Inr after
    | Inr second, Inr first =>
      Void.impossible
        ((overlapping tool starts ends).notAny none member (
          Sql.isFinds .tool loan same,
          Sql.isNullFinds .returned loan open,
          rewrite Sql.atMostHoldsDate .starts ends loan then (Date.leIsDays loan.starts ends).forward first,
          rewrite Sql.atLeastHoldsDate .ends starts loan then (Date.leIsDays starts loan.ends).forward second,
          ()
        ))

def openOf (tool: Nat): Sql.Query Shed Loan := Loans.table.all |> .whereIs .tool tool |> .where .returned Sql.isNull

--| From the rows fetched.
theorem fetchedNone ∀ (shed: Shed) (way: Sql.Way) (tool: Nat) (loan: Loan)
    (none: (openOf tool).reading.means way shed = [])
    (member: loan ∈ shed.loans)
    (same: loan.tool = tool):
    loan.returned ≠ None :=
  open =>
    (openOf tool).noneFound ((openOf tool).fetchNone way shed none) member (
      Sql.isFinds .tool loan same,
      Sql.isNullFinds .returned loan open,
      ()
    )

--| From the first of them.
theorem firstNone ∀ (shed: Shed) (way: Sql.Way) (tool: Nat) (loan: Loan)
    (none: (openOf tool).first.means way shed = None)
    (member: loan ∈ shed.loans)
    (same: loan.tool = tool):
    loan.returned ≠ None :=
  open =>
    (openOf tool).noneFound ((openOf tool).firstNone way shed none) member (
      Sql.isFinds .tool loan same,
      Sql.isNullFinds .returned loan open,
      ()
    )

--| A test that asks another table counts as one more.
theorem allFined ∀ (shed: Shed) (tool: Nat) (loan: Loan)
    (none: (Loans.table.all |> .whereIs .tool tool |> .whereNone Fines.table.all Shed.fineOf.fromTarget).any.value shed
      = False)
    (member: loan ∈ shed.loans)
    (same: loan.tool = tool):
    shed.fines.any (Shed.fineOf.fromTarget.matches loan) = True :=
  match fined: shed.fines.any (Shed.fineOf.fromTarget.matches loan) with
    | True => byComputing
    | False =>
      Void.impossible
        ((Loans.table.all |> .whereIs .tool tool |> .whereNone Fines.table.all Shed.fineOf.fromTarget).notAny none
            member
            (Sql.isFinds .tool loan same, (rewrite fined), ()))
