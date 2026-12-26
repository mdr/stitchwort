--| The rules, for the service as a whole.
namespace Billing.EveryRequest

import Billing.Access (reading, writing)
import Billing.Model (Agency, Invoice, Invoices, Line, State)
import Billing.Model.State (Draft)
import Billing.Proofs (
  addedKeeps,
  draftedKeeps,
  hiredKeeps,
  paidKeeps,
  patchedKeeps,
  relinedKeeps,
  sentKeeps,
  voidedKeeps
)
import Billing.Reads (customersRead, exportedReads, healthReads, listedReads, readingReads, reportedReads, shownReads)
import Billing.Rules (Agency.linesOf, Agency.paid, Keeps, Sound, askedKeeps)
import Billing.Service (respond)
import Std (Bool, Date, Eq, Http, List, Nat, Option, Sql, Text, auto)
import Std.Http (Request)

--| Whatever is asked, by anybody, on any day, the rules still hold at the
--| end of each transaction, with other requests using the database too.
theorem everyRequestKeeps ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (way: Sql.Way) (today: Date)
    (token: Text) (request: Request)
    (before: Sound seen id lines agency):
    Sql.keeps (left => Sound seen id lines left) agency way (Sql.outcome (() => respond today token request)) :=
  let rule := (left: Agency) => Sound seen id lines left
  let behind :=
    (allowed: Billing.Model.Role → Bool) (handler: () → {Sql Agency, Std.Fail, Std.Throw Http.ApiError} Http.Response)
        (keeps: Keeps handler) =>
      askedKeeps rule agency way allowed request handler before (closed =>
        keeps seen id lines agency way.asked closed before)
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps rule agency way (Sql.outcome (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.fixedKeeps _ _ _ _ _ (healthReads.keeps before),
      Http.Route.onKeeps _ _ _ _ _ (new => behind _ _ (hiredKeeps _ _ new)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (new => behind _ _ (addedKeeps new)) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ ((readingReads request _ customersRead).keeps before),
      Http.Route.onKeeps _ _ _ _ _ (ask => (readingReads request _ (listedReads ask)).keeps before) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _ (new => behind _ _ (draftedKeeps today new)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => (readingReads request _ (shownReads id)).keeps before) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _ ((id, patch) => behind _ _ (patchedKeeps id patch)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, new) => behind _ _ (relinedKeeps id new)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => behind _ _ (sentKeeps today id)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => behind _ _ (voidedKeeps id)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, new) => behind _ _ (paidKeeps id new)) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (year => (readingReads request _ (reportedReads today year)).keeps before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (year => (readingReads request _ (exportedReads year)).keeps before)
        (error refused => before),
      ()
    )

--| The day it is, a new token, and what is asked.
type Asked = { today: Date, token: Text, request: Request }

--| The same of any number of requests at once, however the things they do to
--| the database fall between one another.
theorem everyMixtureKeeps ∀ (seen: Bool) (id: Nat) (lines: List Line) (agency: Agency) (turns: List (Sql.Turn Asked))
    (before: Sound seen id lines agency):
    Sound seen id lines
      (Sql.mixed (ask => Sql.outcome (() => respond ask.today ask.token ask.request)) agency turns).now :=
  Sql.everyMixtureKeeps
    (left => Sound seen id lines left) _
    agency
    turns
    (ask way now sound => everyRequestKeeps seen id lines now way ask.today ask.token ask.request sound)
    before

theorem emptySound: Sound False 0 [] { staff = [], customers = [], invoices = [], lines = [], payments = [] } := {
  declared = auto,
  covered = _ none => Std.Void.impossible none,
  unpaid = _ none => Std.Void.impossible none,
  frozen = cases
}

--| (a) An invoice's payments never come to more than its total.
theorem neverOverpaid ∀ (agency: Agency) (invoice: Invoice)
    (sound: Sound False 0 [] agency)
    (there: invoice ∈ agency.invoices):
    agency.paid invoice.id ≤ invoice.total :=
  sound.covered invoice there

--| (b) Two invoices sent in one year with one number are one invoice.
theorem numbersDiffer ∀ (agency: Agency) (a b: Invoice) (year number: Nat)
    (sound: Sound False 0 [] agency)
    (inA: a ∈ agency.invoices)
    (inB: b ∈ agency.invoices)
    (yearA: a.year = Some year)
    (yearB: b.year = Some year)
    (numberA: a.number = Some number)
    (numberB: b.number = Some number):
    a = b :=
  Invoices.table.sameRowAll
    (.year, .number)
    sound.declared.left.keyed
    inA
    inB
    (Eq.trans yearA yearB.flipped)
    (Eq.trans numberA numberB.flipped)
    (Inl byComputing)
    (rewrite yearA, numberA)

--| (c) Whatever requests come after an invoice was sent, its lines are the
--| ones it has now.
theorem linesStay ∀ (agency: Agency) (turns: List (Sql.Turn Asked)) (invoice: Invoice)
    (sound: Sound False 0 [] agency)
    (there: invoice ∈ agency.invoices)
    (notDraft: invoice.state ≠ Draft):
    let after := (Sql.mixed (ask => Sql.outcome (() => respond ask.today ask.token ask.request)) agency turns).now
    after.linesOf invoice.id = agency.linesOf invoice.id :=
  let now: Sound True invoice.id (agency.linesOf invoice.id) agency :=
    { sound | frozen = _ => ((invoice, there, byComputing, notDraft), byComputing) }
  ((everyMixtureKeeps True invoice.id (agency.linesOf invoice.id) agency turns now).frozen byComputing).right
