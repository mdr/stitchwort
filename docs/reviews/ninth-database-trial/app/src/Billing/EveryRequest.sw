--| The rules, for the service as a whole.
namespace Billing.EveryRequest

import Billing.Access (NewMember, hired, hiring, memberBy, reading, writing)
import Billing.Customers (NewCustomer)
import Billing.Invoicing (
  InvoicePatch,
  NewCredit,
  NewInvoice,
  NewLine,
  NewPayment,
  credited,
  disputed,
  drafted,
  paid,
  patched,
  relined,
  resolved,
  sent,
  voided
)
import Billing.Model (Agency, Member, Role, Staff, Invoice, Invoices, Line, State)
import Billing.Model.Role (Reader)
import Billing.Model.State (Draft)
import Billing.Proofs (
  addedKeeps,
  creditedKeeps,
  disputedKeeps,
  draftedKeeps,
  hiredKeeps,
  paidKeeps,
  patchedKeeps,
  relinedKeeps,
  resolvedKeeps,
  sentKeeps,
  voidedKeeps
)
import Billing.Reads (
  customersRead,
  exportedReads,
  healthReads,
  listExportedReads,
  listedReads,
  readingReads,
  reportedReads,
  shownReads
)
import Billing.Rules (Agency.credited, Agency.linesOf, Agency.paid, Agency.settled, Keeps, Sound, askedKeeps)
import Billing.Service (Paths, respond)
import Billing.Steps (onKeepsRead)
import Std (Bool, Crypto, Date, Eq, Http, List, Nat, Option, Secret, Sql, Text, auto)
import Std.Http (Request)
import Std.Http.Fit (Fits)

--| Something said of every handler that writes, behind its look at who asks.
type Writes (today: Date) (token: Text)
    (request: Request) (holds: (() → {Sql Agency, Std.Fail, Std.Throw Http.ApiError} Http.Response) → Prop): Prop = {
  hires: ∀ (new: NewMember) => holds (() => hiring request (hired token (Crypto.sha256Hex token) new)),
  adds: ∀ (new: NewCustomer) => holds (() => writing request (Billing.Customers.added new)),
  drafts: ∀ (new: NewInvoice) => holds (() => writing request (drafted today new)),
  patches: ∀ (id: Nat) (patch: InvoicePatch) => holds (() => writing request (patched id patch)),
  relines: ∀ (id: Nat) (new: List NewLine) => holds (() => writing request (relined id new)),
  sends: ∀ (id: Nat) => holds (() => writing request (sent today id)),
  disputes: ∀ (id: Nat) => holds (() => writing request (disputed id)),
  resolves: ∀ (id: Nat) => Paths.resolve.read request request.path = Fits (id, [])
    → holds (() => writing request (resolved id)),
  voids: ∀ (id: Nat) => holds (() => writing request (voided id)),
  pays: ∀ (id: Nat) (new: NewPayment) => holds (() => writing request (paid id new)),
  credits: ∀ (id: Nat) (new: NewCredit) => holds (() => writing request (credited today id new))
}

--| Every request keeps a rule that the handlers that write keep: the routes,
--| once for all rules.
theorem everyRequest ∀ (rule: Agency → Prop) (agency: Agency) (way: Sql.Way) (today: Date) (token: Text)
    (request: Request) (before: rule agency)
    (writes: Writes today token request (answer => Sql.keeps rule agency way (Sql.outcome answer))):
    Sql.keeps rule agency way (Sql.outcome (() => respond today token request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps rule agency way (Sql.outcome (() => answer ())))
    before
    (allowed => before)
    (
      Http.Route.fixedKeeps _ _ _ _ _ (healthReads.keeps before),
      Http.Route.onKeeps _ _ _ _ _ (new => writes.hires new) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (new => writes.adds new) (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ ((readingReads request _ customersRead).keeps before),
      Http.Route.onKeeps _ _ _ _ _ (ask => (readingReads request _ (listedReads ask)).keeps before) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _
        (ask => (readingReads request _ (listExportedReads ask)).keeps before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (new => writes.drafts new) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => (readingReads request _ (shownReads id)).keeps before) (error refused =>
        before),
      Http.Route.onKeeps _ _ _ _ _ ((id, patch) => writes.patches id patch) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, new) => writes.relines id new) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => writes.sends id) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (id => writes.disputes id) (error refused => before),
      onKeepsRead _ _ _ _ _ (id reads => writes.resolves id reads) (error => before),
      Http.Route.onKeeps _ _ _ _ _ (id => writes.voids id) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, new) => writes.pays id new) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ ((id, new) => writes.credits id new) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (year => (readingReads request _ (reportedReads today year)).keeps before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (year => (readingReads request _ (exportedReads year)).keeps before)
        (error refused => before),
      ()
    )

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
  everyRequest rule agency way today token request before {
    hires = new => behind _ _ (hiredKeeps _ _ new),
    adds = new => behind _ _ (addedKeeps new),
    drafts = new => behind _ _ (draftedKeeps today new),
    patches = number patch => behind _ _ (patchedKeeps number patch),
    relines = number new => behind _ _ (relinedKeeps number new),
    sends = number => behind _ _ (sentKeeps today number),
    disputes = number => behind _ _ (disputedKeeps number),
    resolves = number _ => behind _ _ (resolvedKeeps number),
    voids = number => behind _ _ (voidedKeeps number),
    pays = number new => behind _ _ (paidKeeps number new),
    credits = number new => behind _ _ (creditedKeeps today number new)
  }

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

theorem emptySound: Sound False 0 [] {
      staff = [],
      customers = [],
      invoices = [],
      lines = [],
      payments = [],
      credits = []
    } :=
  {
    declared = auto,
    balanced = _ none => Std.Void.impossible none,
    unsettled = _ none => Std.Void.impossible none,
    frozen = cases
  }

--| (a) The payments and the credits of an invoice together never come to more
--| than its total.
theorem neverOversettled ∀ (agency: Agency) (invoice: Invoice)
    (sound: Sound False 0 [] agency)
    (there: invoice ∈ agency.invoices):
    agency.paid invoice.id + agency.credited invoice.id ≤ invoice.total :=
  arithmetic [sound.balanced invoice there]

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

--| Whoever asks is a reader, or nobody the agency knows.
def ByReader (agency: Agency) (request: Request): Prop :=
  ∀ (token: Secret) (member ∈ agency.staff) => request.bearer = Some token
    → member.tokenHash = Crypto.sha256Hex token.reveal
    → member.role = Reader

--| A handler that a reader may not use does nothing when one asks for it.
theorem askedByReader ∀ (rule: Agency → Prop) (agency: Agency) (way: Sql.Way) (allowed: Role → Bool) (request: Request)
    (handler: () → {Sql Agency, Std.Fail, Std.Throw Http.ApiError} Http.Response) (before: rule agency)
    (reader: ByReader agency request)
    (barred: allowed Reader = False):
    Sql.keeps rule agency way (Sql.outcome (() => Billing.Access.asked allowed request handler)) :=
  let (closed, same) := Sql.Closed.aroundIs
  rewrite same then
    match bearer: request.bearer with
      | None => before
      | Some token =>
        match found: (memberBy token).first.means way agency with
          | None => before
          | Some member =>
            let (there, its) :=
              Staff.table.all.firstWhereIs .tokenHash (Crypto.sha256Hex token.reveal) way agency member found
            rewrite reader token member there bearer its, barred then before

--| (e) A reader's request keeps every rule there is.
theorem readersKeepAll ∀ (rule: Agency → Prop) (agency: Agency) (way: Sql.Way) (today: Date)
    (token: Text) (request: Request)
    (reader: ByReader agency request) (before: rule agency):
    Sql.keeps rule agency way (Sql.outcome (() => respond today token request)) :=
  let refused :=
    (allowed: Role → Bool) (handler: () → {Sql Agency, Std.Fail, Std.Throw Http.ApiError} Http.Response)
        (barred: allowed Reader = False) =>
      askedByReader rule agency way allowed request handler before reader barred
  everyRequest rule agency way today token request before {
    hires = _ => refused _ _ byComputing,
    adds = _ => refused _ _ byComputing,
    drafts = _ => refused _ _ byComputing,
    patches = _ _ => refused _ _ byComputing,
    relines = _ _ => refused _ _ byComputing,
    sends = _ => refused _ _ byComputing,
    disputes = _ => refused _ _ byComputing,
    resolves = _ _ => refused _ _ byComputing,
    voids = _ => refused _ _ byComputing,
    pays = _ _ => refused _ _ byComputing,
    credits = _ _ => refused _ _ byComputing
  }

--| What a reader asks, or somebody the agency doesn't know.
type ReaderAsked (agency: Agency) = {
  asked: Asked,
  reader: ByReader agency asked.request
}

--| (e) However many requests come from readers, they leave the agency as it was.
theorem readersChangeNothing ∀ (agency: Agency)
    (turns: List (Sql.Turn (ReaderAsked agency))):
    (Sql.mixed (ask => Sql.outcome (() => respond ask.asked.today ask.asked.token ask.asked.request)) agency turns).now
      = agency :=
  Sql.everyMixtureKeeps
    (left => left = agency) _
    agency
    turns
    (ask way now same =>
      readersKeepAll
        (left => left = agency)
        now
        way
        ask.asked.today
        ask.asked.token
        ask.asked.request
        (rewrite same then ask.reader)
        same)
    byComputing
