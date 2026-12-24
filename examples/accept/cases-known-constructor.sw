-- `cases` closes a case whose facts contradict each other once one is put
-- into the other (SW-8050; docs/syntax.md, "cases"): a fact that says what
-- constructor a value is, `head.returned = Some day`, beside an equation that
-- mentions the value and computes to different constructors with it,
-- `head.returned.isNone = True`. A split replaces its value where the case
-- shows it; `row.isOpen` hides `row.returned` until it is unfolded, so the
-- test comes to light after the split and was split again, as if nothing
-- were known of it, into a case that can't be.

import Std (List)

type Loan = { id: Nat, book: Nat, returned: Option Nat }

def Loan.isOpen (loan: Loan): Bool := loan.returned.isNone

--| The loan as a return of the loan `id` on the day `today` leaves it.
def returning (id today: Nat) (row: Loan): Loan :=
  if row.id == id && row.returned.isNone then { row | returned = Some today } else row

--| A return opens no loan: a book's open loans are no more than before.
theorem returningShrinks ∀ (loans: List Loan) (id today book: Nat):
    ((loans.map (returning id today)).filter (row => row.book == book && row.isOpen)).length
      ≤ (loans.filter (row => row.book == book && row.isOpen)).length :=
  match loans with
    | [] => byComputing
    | [head, ..rest] =>
      let fewer := returningShrinks rest id today book
      cases

-- The value needn't be a variable's field, nor the function `isNone`: any
-- stuck value, and any function that computes on the constructor.
theorem ofACall ∀ (g: Nat → Option Nat) (n: Nat) (known: g n = Some 1) (fact: (g n).isNone = True): n = 5 := cases

type Tag (o: Option Nat) = | Plain | Marked

def Tag.marked [o: Option Nat] (tag: Tag o): Bool := match tag with
  | Plain => False
  | Marked => True

-- Where the fact depends on the value elsewhere (`tag`'s type holds `g n`,
-- so the fact with a variable in its place has no type), `cases` doesn't
-- put the constructor in, and goes on as it did.
theorem indexed ∀ (g: Nat → Option Nat) (n: Nat)
    (tag: Tag (g n))
    (known: g n = Some 1)
    (fact: ((g n).isNone && tag.marked) = True)
    (given: n = 5):
    n = 5 :=
  cases
