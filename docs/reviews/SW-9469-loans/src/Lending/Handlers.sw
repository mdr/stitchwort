--| Each handler that writes, followed from read to write: what it keeps.
namespace Lending.Handlers
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Model (..)
import Lending.Model (Members)
import Lending.Service (Member.mostLoans)
import Lending.Rules (..)
import Lending.Service (..)
import Std (Clock, Date, Nat, Option, Result, Sql, Text, auto)
import Std.Sql.Clash (CantHold, Taken)
import Std.Http (Status)

--| The writes of the service that lend nothing, each by itself and in any state.
type Keeping (rule: Library → Prop): Prop = {
  extends: ∀ (loan: Nat) (due: Date) (renewals: Nat) => (extend loan due renewals).Keeps rule,
  givesBack: ∀ (loan: Nat) (day: Date) => (giveBack loan day).Keeps rule,
  collects: ∀ (reservation: Nat) => (collected reservation).Keeps rule,
  reserves: ∀ (book member: Nat) => (reserve book member).Keeps rule,
  keeps: ∀ (reservation copy: Nat) => (keep reservation copy).Keeps rule,
  addsBook: ∀ (isbn title authors: Text) => (addBook isbn title authors).Keeps rule,
  addsCopy: ∀ (book: Nat) => (addCopy book).Keeps rule
}

theorem keepingSound: Keeping Library.Sound := {
  extends = extendSound,
  givesBack = giveBackSound,
  collects = id now after before done => rewrite (collected id).savedIs now after done then before,
  reserves = book member now after id before done =>
    rewrite (reserve book member).savedIs now id after done then before,
  keeps = id copy now after before done => rewrite (keep id copy).savedIs now after done then before,
  addsBook = isbn title authors now after id before done =>
    rewrite (addBook isbn title authors).savedIs now id after done then before,
  addsCopy = book now after id before done => rewrite (addCopy book).savedIs now id after done then before
}

theorem borrowedKeeps ∀ (library: Library) (way: Sql.Way) (day: Date) (asked: Borrowing) (before: library.Sound):
    Sql.keeps Library.Sound library way (Sql.outcome (() => borrowed day asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match again: (loanByRequest asked.request).first.means way library with
      | Some loan =>
        match loan.member == asked.member with
          | True => before
          | False => before
      | None =>
        match known: (memberById asked.member).first.means way.asked library with
          | None => before
          | Some borrower =>
            match (bookById asked.book).any.value library with
              | False => before
              | True =>
                match room: ((outTo asked.member).total Sql.count).value library ≥ borrower.mostLoans with
                  | True => before
                  | False =>
                    let (isMember, its) :=
                      Members.table.all.firstWhereIs .id asked.member way.asked library borrower known
                    match (keptFor asked.member asked.book).first.means way.asked.asked.asked.asked library with
                      | None =>
                        match (free asked.book).first.means way.asked.asked.asked.asked.asked library with
                          | None => before
                          | Some copy =>
                            match isIn: (outOf copy.id).any.value library with
                              | True => before
                              | False =>
                                match ran: (lend asked.request copy.id asked.member (day.addDays loanDays)).onModel
                                    way.asked.asked.asked.asked.asked.asked.asked library with
                                  | Ok (id, after) =>
                                    lendSound library after asked.request copy.id asked.member
                                      (day.addDays loanDays)
                                      id
                                      before
                                      borrower
                                      isMember
                                      its
                                      (roomLeft asked.member borrower.mostLoans library room)
                                      isIn
                                      (Sql.Add.onModelSaved _ _ library after id ran)
                                  | Err clash =>
                                    match clash with
                                      | CantHold _ _ _ => before
                                      | _ => before
                      | Some reservation =>
                        match reservation.copy with
                          | None => before
                          | Some copy =>
                            match isIn: (outOf copy).any.value library with
                              | True => before
                              | False =>
                                match ran: (lend asked.request copy asked.member (day.addDays loanDays)).onModel
                                    way.asked.asked.asked.asked.asked.asked library with
                                  | Err clash =>
                                    match clash with
                                      | CantHold _ _ _ => before
                                      | _ => before
                                  | Ok (id, after) =>
                                    let kept :=
                                      lendSound library after asked.request copy asked.member
                                        (day.addDays loanDays)
                                        id
                                        before
                                        borrower
                                        isMember
                                        its
                                        (roomLeft asked.member borrower.mostLoans library room)
                                        isIn
                                        (Sql.Add.onModelSaved _ _ library after id ran)
                                    match gone: (collected reservation.id).apply after with
                                      | Err _ => before
                                      | Ok left => keepingSound.collects _ after left kept gone

theorem returnedKeeps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (library: Library) (way: Sql.Way) (day: Date) (id: Nat) (before: rule library):
    Sql.keeps rule library way (Sql.outcome (() => returned day id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (loanById id).first.means way library with
      | None => before
      | Some loan =>
        match (copyById loan.copy).first.means way.asked library with
          | None => before
          | Some copy =>
            match loan.returned.isSome with
              | True => before
              | False =>
                match ran: (giveBack id day).apply library with
                  | Err _ => before
                  | Ok after =>
                    let kept := writes.givesBack _ _ library after before ran
                    match (queue copy.book).first.means way.asked.asked after with
                      | None => kept
                      | Some next =>
                        match put: (keep next.id copy.id).apply after with
                          | Err _ => before
                          | Ok left => writes.keeps _ _ after left kept put

theorem reservedKeeps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (library: Library) (way: Sql.Way) (asked: Reserving) (before: rule library):
    Sql.keeps rule library way (Sql.outcome (() => reserved asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (memberById asked.member).any.value library with
      | False => before
      | True =>
        match (bookById asked.book).any.value library with
          | False => before
          | True =>
            match (free asked.book).first.means way.asked.asked library with
              | Some _ => before
              | None =>
                match ran: (reserve asked.book asked.member).onModel way.asked.asked.asked library with
                  | Ok (id, after) =>
                    writes.reserves _ _ library after id before (Sql.Add.onModelSaved _ _ library after id ran)
                  | Err clash =>
                    match clash with
                      | Taken _ => before
                      | _ => before
