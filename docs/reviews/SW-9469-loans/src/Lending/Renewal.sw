--| The renewal, apart from the other handlers: its proof takes the most memory.
namespace Lending.Renewal
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Handlers (Keeping)
import Lending.Model (..)
import Lending.Rules (..)
import Lending.Service (..)
import Std (Date, List, Nat, Option, Result, Sql, auto)
import Std.Sql.Clash (Taken)
import Std.Http (Status)

theorem renewedKeeps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (library: Library) (way: Sql.Way) (day: Date) (id: Nat) (asked: Renewing) (before: rule library):
    Sql.keeps rule library way (Sql.outcome (() => renewed day id asked)) :=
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
                match loan.renewals == asked.renewal ∧ asked.renewal > 0 with
                  | True => before
                  | False =>
                    match loan.renewals ≥ mostRenewals with
                      | True => before
                      | False =>
                        match asked.renewal != loan.renewals + 1 with
                          | True => before
                          | False =>
                            match (queue copy.book).first.means way.asked.asked library with
                              | Some _ => before
                              | None =>
                                match ran: (extend id (day.addDays loanDays) asked.renewal).apply library with
                                  | Err _ => before
                                  | Ok after => writes.extends _ _ _ library after before ran
