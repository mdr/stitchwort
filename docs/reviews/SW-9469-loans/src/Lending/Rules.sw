--| The rules of the lending library, and that each change to its tables keeps them.
namespace Lending.Rules
import Lending.Model (..)
import Lending.Model (Loans)
import Lending.Model (Members)
import Lending.Service (Member.mostLoans)
import Std (Bool, Date, List, Nat, Option, Result, Sql, Text, Void, auto)

--| 1 for a loan that the member has at home, and 0 for any other.
def atHome (member: Nat) (loan: Loan): Nat := if loan.member == member && loan.returned.isNone then 1 else 0

--| (a) No member has more loans than they may: five, or ten for a member of staff.
def Library.Limited (library: Library): Prop :=
  ∀ (member ∈ library.members) => library.loans.sumBy (atHome member.id) ≤ member.mostLoans

--| Two of the loans that are out with one copy are one loan.
def eachOnce (loans: List Loan): Prop :=
  ∀ (a b ∈ loans) => a.returned = None → b.returned = None → a.copy = b.copy → a = b

--| (b) No copy is lent twice.
def Library.LentOnce (library: Library): Prop := eachOnce library.loans

def Library.Sound (library: Library): Prop := library.Limited ∧ library.LentOnce ∧ Members.table.Keyed library

--| What the service counts is what the rule counts.
theorem countedIs ∀ (member: Nat) (library: Library):
    ((outTo member).total Sql.count).value library = library.loans.sumBy (atHome member) :=
  Sql.Query.countWhereAll _ (atHome member) library (loan => cases)

--| Where the service counted fewer than five, there is room for one more.
theorem roomLeft ∀ (member most: Nat) (library: Library)
    (counted: (((outTo member).total Sql.count).value library ≥ most) = False):
    library.loans.sumBy (atHome member) < most :=
  rewrite <- countedIs member library then arithmetic

--| A new loan keeps the rules where the member had room for one more and the copy was in.
theorem lendSound ∀ (library after: Library) (request: Text) (copy member: Nat) (due: Date) (id: Nat)
    (before: library.Sound) (borrower: Member)
    (known: borrower ∈ library.members)
    (its: borrower.id = member)
    (room: library.loans.sumBy (atHome member) < borrower.mostLoans)
    (isIn: (outOf copy).any.value library = False)
    (done: (lend request copy member due).Allows library (Ok (id, after))):
    after.Sound :=
  let free: ∀ (loan ∈ library.loans) => loan.returned = None → loan.copy ≠ copy := loan there isOut same =>
    (outOf copy).notAny isIn there (Sql.isNullFinds .returned loan isOut, Sql.isFinds .copy loan same, ())
  (
    (each isAfter =>
      let there: each ∈ library.members :=
        rewrite (lend request copy member due).savedIs library id after done at isAfter then isAfter
      let added := Loans.table.addSum (atHome each.id) done
      match same: member == each.id with
        | True =>
          let one: borrower = each :=
            Members.table.sameRow .id before.right.right known there
              (rewrite its then same.read)
              byComputing
              byComputing
          rewrite same.read, one at room then arithmetic
        | False => arithmetic [before.left each there]),
    (rewrite (lend request copy member due).savedIs library id after done then
      (a inA b inB outA outB same =>
        match inA, inB with
          | Inl isA, Inl isB => rewrite <- isA, <- isB
          | Inl isNew, Inr old => Void.impossible (free b old outB (rewrite <- isNew at same then same.flipped))
          | Inr old, Inl isNew => Void.impossible (free a old outA (rewrite <- isNew at same then same))
          | Inr oldA, Inr oldB => before.right.left a oldA b oldB outA outB same)),
    rewrite (lend request copy member due).savedIs library id after done then before.right.right
  )

--| A change of some loans that moves no copy and brings none out again lends none twice.
theorem onceChanged ∀ (loans: List Loan) (which: Loan → Bool) (change: Loan → Loan) (before: eachOnce loans)
    (sameCopy: ∀ (r: Loan) => (change r).copy = r.copy)
    (wasOut: ∀ (r: Loan) => (change r).returned = None → r.returned = None):
    eachOnce (loans.map (r => if which r then change r else r)) :=
  let made := (r: Loan) => if which r then change r else r
  let copies: ∀ (r: Loan) => (made r).copy = r.copy := r =>
    match which r with
      | True => sameCopy r
      | False => byComputing
  let outs: ∀ (r: Loan) => (made r).returned = None → r.returned = None := r =>
    match which r with
      | True => wasOut r
      | False => isOut => isOut
  a inA b inB outA outB same =>
    let (x, inX, isX) := List.memMapElim _ _ _ inA
    let (y, inY, isY) := List.memMapElim _ _ _ inB
    let one: x = y :=
      before x inX y inY
        (outs x (rewrite isX then outA))
        (outs y (rewrite isY then outB))
        (rewrite <- copies x, <- copies y, isX, isY then same)
    rewrite <- isX, <- isY, one

--| A change of some loans that gives nobody one more at home leaves the counts no higher.
theorem countsChanged ∀ (loans: List Loan) (which: Loan → Bool) (change: Loan → Loan) (member: Nat)
    (noMore: ∀ (r: Loan) => atHome member (change r) ≤ atHome member r):
    (loans.map (r => if which r then change r else r)).sumBy (atHome member) ≤ loans.sumBy (atHome member) :=
  rewrite List.sumByMap then
    List.sumByLe loans (atHome member) (r => atHome member (if which r then change r else r)) (r =>
      match which r with
        | True => noMore r
        | False => auto)

--| A later due date keeps them, whichever loan it is of.
theorem extendSound ∀ (loan: Nat) (due: Date) (renewals: Nat): (extend loan due renewals).Keeps Library.Sound :=
  library after before done =>
    rewrite (extend loan due renewals).savedIs library after done then
      (
        (each there =>
          Nat.leTrans _ _ _ (countsChanged library.loans _ _ each.id (r => auto)) (before.left each there)),
        (onceChanged library.loans _ (r => { r | due, renewals }) before.right.left (r => byComputing) (r isOut =>
          isOut)),
        before.right.right
      )

theorem backIsNotHome ∀ (member: Nat) (day: Date) (r: Loan):
    atHome member { r | returned = Some day } ≤ atHome member r :=
  cases

--| A return keeps them: who had the copy has one loan less.
theorem giveBackSound ∀ (loan: Nat) (day: Date): (giveBack loan day).Keeps Library.Sound := library after before done =>
  rewrite (giveBack loan day).savedIs library after done then
    (
      (each there =>
        Nat.leTrans _ _ _
          (countsChanged library.loans _ _ each.id (r => backIsNotHome each.id day r))
          (before.left each there)),
      (onceChanged library.loans _ (r => { r | returned = Some day }) before.right.left (r => byComputing) (r isBack =>
        Void.impossible (Option.someNotNone day isBack))),
      before.right.right
    )
