--| The requests that only read keep every rule.
namespace Billing.Reads

import Billing.Access (memberBy, reading)
import Billing.Model (Agency, Invoice)
import Std (Bool, Date, Fail, Nat, Sql, Throw)
import Std.Http (ApiError, Request, Response)

--| Finding who asks is a read, so a handler that only reads still does behind it.
theorem readingReads ∀ (request: Request) (handler: () → {Throw ApiError, Fail, Sql Agency} Response)
    (reads: Sql.OnlyReads handler):
    Sql.OnlyReads (() => reading request handler) :=
  rule =>
    Sql.Steps.transaction
      (match bearer: request.bearer with
        | None => _ => byComputing
        | Some token => now way kept =>
          match found: (memberBy token).first.means way now with
            | None => _ => byComputing
            | Some member => reads rule)

theorem customersRead: Sql.OnlyReads Billing.Customers.listed := rule => cases
theorem shownReads ∀ (id: Nat): Sql.OnlyReads (Billing.Invoicing.shown id) := rule => cases
theorem pageReads ∀ (ask: Billing.Listing.Ask) (limit: Nat) (list: Sql.Ordered Agency Invoice Invoice):
    Sql.OnlyReads (Billing.Listing.page ask limit list) :=
  rule => cases
theorem listedReads ∀ (ask: Billing.Listing.Ask): Sql.OnlyReads (Billing.Listing.listed ask) := rule =>
  let limit := ask.limit.getOr 20
  let bad: Bool := limit == 0 ∨ limit > 100
  match is: bad, search: ask.wanted.search with
    | True, _ => _ => byComputing
    | False, None => pageReads ask limit _ rule
    | False, Some text => _ _ _ => pageReads ask limit _ rule
theorem listExportedReads ∀ (ask: Billing.Listing.Export): Sql.OnlyReads (Billing.Listing.exported ask) := rule => cases
theorem reportedReads ∀ (today: Date) (year: Nat): Sql.OnlyReads (Billing.Reports.reported today year) := rule => cases
theorem exportedReads ∀ (year: Nat): Sql.OnlyReads (Billing.Reports.exported year) := rule => cases
theorem healthReads: Sql.OnlyReads Billing.Service.health := rule => cases
