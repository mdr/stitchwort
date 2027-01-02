--| (c) The statuses that the writing handlers refuse with, where they don't answer.
namespace Lending.Refusing
import Lending.Api (..)
import Lending.Handlers (..)
import Lending.Model (..)
import Lending.Rules (..)
import Lending.Service (..)
import Std (Date, List, Nat, Option, Result, Sql, Text, auto)
import Std.Http (ApiError)
import Std.Sql.Clash (CantHold, Taken)

--| If the handler refused, it was with one of these statuses.
def RefusedWith (codes: List Nat) (answer: Result (Result a ApiError) Text): Prop := match answer with
  | Ok (Err refused) => refused.status.code ∈ codes
  | _ => Unit

--| No such member or book, a `request_id` that can't be kept, or a database too busy.
theorem borrowedRefuses ∀ (library: Library) (way: Sql.Way) (day: Date) (asked: Borrowing):
    Sql.keepsAnswering
      (_ => Unit)
      (_ answer => RefusedWith [404, 422, 503] answer)
      library
      way
      (Sql.outcome (() => borrowed day asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match again: (loanByRequest asked.request).first.means way library with
      | Some loan =>
        match loan.member == asked.member with
          | True => (byComputing, auto)
          | False => (byComputing, auto)
      | None =>
        match known: (memberById asked.member).first.means way.asked library with
          | None => (byComputing, auto)
          | Some borrower =>
            match (bookById asked.book).any.value library with
              | False => (byComputing, auto)
              | True =>
                match room: ((outTo asked.member).total Sql.count).value library ≥ borrower.mostLoans with
                  | True => (byComputing, auto)
                  | False =>
                    match (keptFor asked.member asked.book).first.means way.asked.asked.asked.asked library with
                      | None =>
                        match (free asked.book).first.means way.asked.asked.asked.asked.asked library with
                          | None => (byComputing, auto)
                          | Some copy =>
                            match isIn: (outOf copy.id).any.value library with
                              | True => (byComputing, auto)
                              | False =>
                                match ran: (lend asked.request copy.id asked.member (day.addDays loanDays)).onModel
                                    way.asked.asked.asked.asked.asked.asked.asked library with
                                  | Ok (id, after) => (byComputing, auto)
                                  | Err clash =>
                                    match clash with
                                      | CantHold _ _ _ => (byComputing, auto)
                                      | _ => (byComputing, auto)
                      | Some reservation =>
                        match reservation.copy with
                          | None => (byComputing, auto)
                          | Some copy =>
                            match isIn: (outOf copy).any.value library with
                              | True => (byComputing, auto)
                              | False =>
                                match ran: (lend asked.request copy asked.member (day.addDays loanDays)).onModel
                                    way.asked.asked.asked.asked.asked.asked library with
                                  | Err clash =>
                                    match clash with
                                      | CantHold _ _ _ => (byComputing, auto)
                                      | _ => (byComputing, auto)
                                  | Ok (id, after) =>
                                    match gone: (collected reservation.id).apply after with
                                      | Err _ => (byComputing, auto)
                                      | Ok left => (byComputing, auto)

--| No such loan, or a database too busy.
theorem renewedRefuses ∀ (library: Library) (way: Sql.Way) (day: Date) (id: Nat) (asked: Renewing):
    Sql.keepsAnswering
      (_ => Unit)
      (_ answer => RefusedWith [404, 503] answer)
      library
      way
      (Sql.outcome (() => renewed day id asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (loanById id).first.means way library with
      | None => (byComputing, auto)
      | Some loan =>
        match (copyById loan.copy).first.means way.asked library with
          | None => (byComputing, auto)
          | Some copy =>
            match loan.returned.isSome with
              | True => (byComputing, auto)
              | False =>
                match loan.renewals == asked.renewal ∧ asked.renewal > 0 with
                  | True => (byComputing, auto)
                  | False =>
                    match loan.renewals ≥ mostRenewals with
                      | True => (byComputing, auto)
                      | False =>
                        match asked.renewal != loan.renewals + 1 with
                          | True => (byComputing, auto)
                          | False =>
                            match (queue copy.book).first.means way.asked.asked library with
                              | Some _ => (byComputing, auto)
                              | None =>
                                match ran: (extend id (day.addDays loanDays) asked.renewal).apply library with
                                  | Err _ => (byComputing, auto)
                                  | Ok after => (byComputing, auto)

--| No such loan, or a database too busy.
theorem returnedRefuses ∀ (library: Library) (way: Sql.Way) (day: Date) (id: Nat):
    Sql.keepsAnswering
      (_ => Unit)
      (_ answer => RefusedWith [404, 503] answer)
      library
      way
      (Sql.outcome (() => returned day id)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (loanById id).first.means way library with
      | None => (byComputing, auto)
      | Some loan =>
        match (copyById loan.copy).first.means way.asked library with
          | None => (byComputing, auto)
          | Some copy =>
            match loan.returned.isSome with
              | True => (byComputing, auto)
              | False =>
                match ran: (giveBack id day).apply library with
                  | Err _ => (byComputing, auto)
                  | Ok after =>
                    match (queue copy.book).first.means way.asked.asked after with
                      | None => (byComputing, auto)
                      | Some next =>
                        match put: (keep next.id copy.id).apply after with
                          | Err _ => (byComputing, auto)
                          | Ok left => (byComputing, auto)

--| No such member or book, or a database too busy.
theorem reservedRefuses ∀ (library: Library) (way: Sql.Way) (asked: Reserving):
    Sql.keepsAnswering
      (_ => Unit)
      (_ answer => RefusedWith [404, 503] answer)
      library
      way
      (Sql.outcome (() => reserved asked)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match (memberById asked.member).any.value library with
      | False => (byComputing, auto)
      | True =>
        match (bookById asked.book).any.value library with
          | False => (byComputing, auto)
          | True =>
            match (free asked.book).first.means way.asked.asked library with
              | Some _ => (byComputing, auto)
              | None =>
                match ran: (reserve asked.book asked.member).onModel way.asked.asked.asked library with
                  | Ok (id, after) => (byComputing, auto)
                  | Err clash =>
                    match clash with
                      | Taken _ => (byComputing, auto)
                      | _ => (byComputing, auto)
