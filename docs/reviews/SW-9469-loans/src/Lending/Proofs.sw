--| What no request can do, whatever it holds and whatever else goes on.
namespace Lending.Proofs
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Catalogue (looked, Answer, Found, Unknown, Down, Rubbish)
import Lending.Handlers (..)
import Lending.Model (..)
import Lending.Renewal (..)
import Lending.Rules (..)
import Lending.Service (..)
import Std (Clock, Date, Http, Instant, List, Nat, Result, Sql, Text, Void, auto)
import Std.Sql.Clash (Taken)
import Std.Http (ApiError, Client, Origin, Request, Response, Route)

theorem loansOfReads ∀ (member: Nat): Sql.OnlyReads (() => loansOf member) := rule =>
  cases then Sql.Steps.transaction cases
theorem overdueReads ∀ (day: Date): Sql.OnlyReads [r := ApiError] (() => overdueOn day) := rule => cases
theorem foundReads ∀ (search: Search): Sql.OnlyReads (() => found search) := rule => cases

-- The whole service.

--| What is known of a rule when every request keeps it: its writes do, and the handler that lends.
type Served (rule: Library → Prop): Prop = {
  writes: Keeping rule,
  lends: ∀ (library: Library) (way: Sql.Way) (day: Date) (asked: Borrowing) => rule library
    → Sql.keeps rule library way (Sql.outcome (() => borrowed day asked))
}

theorem borrowedServed ∀ [rule: Library → Prop]
    (served: Served rule)
    (library: Library) (way: Sql.Way) (now: Instant) (answers: Client.Answers)
    (asked: Borrowing) (before: rule library):
    Sql.keeps rule library way (Sql.outcomeCalling now answers (() => borrowedToday asked)) :=
  Sql.keepsAtWithCalls
    [service := () => borrowedToday asked]
    (Sql.keepsWithClock (served.lends library way now.date asked before))

theorem renewedServed ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (library: Library) (way: Sql.Way) (now: Instant) (answers: Client.Answers) (id: Nat)
    (asked: Renewing) (before: rule library):
    Sql.keeps rule library way (Sql.outcomeCalling now answers (() => renewedToday id asked)) :=
  Sql.keepsAtWithCalls
    [service := () => renewedToday id asked]
    (Sql.keepsWithClock (renewedKeeps writes library way now.date id asked before))

theorem returnedServed ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (library: Library) (way: Sql.Way) (now: Instant) (answers: Client.Answers) (id: Nat) (before: rule library):
    Sql.keeps rule library way (Sql.outcomeCalling now answers (() => returnedToday id)) :=
  Sql.keepsAtWithCalls
    [service := () => returnedToday id]
    (Sql.keepsWithClock (returnedKeeps writes library way now.date id before))

theorem stockedSteps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (isbn title authors: Text) (copies: Nat):
    Sql.Steps rule (() => stocked isbn title authors copies) :=
  Sql.Steps.transaction (now way kept =>
    match ran: (addBook isbn title authors).onModel way now with
      | Err clash => cases
      | Ok (id, after) =>
        Both
          (writes.addsBook isbn title authors now after id kept (Sql.Add.onModelSaved _ way now after id ran))
          (Sql.Steps.forEachThen
            (_ now way kept =>
              match ran: (addCopy id).onModel way now with
                | Err _ => _ => byComputing
                | Ok (copy, after) =>
                  (writes.addsCopy id now after copy kept (Sql.Add.onModelSaved _ way now after copy ran), byComputing))
            byComputing))

theorem cataloguedSteps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (isbn: Text) (copies: Nat) (answer: Answer):
    Sql.Steps rule (() => catalogued isbn copies answer) :=
  match answer with
    | Found title authors => stockedSteps writes isbn title authors copies
    | Unknown => cases
    | Down why => cases
    | Rubbish why => cases

theorem wantedReads ∀ (new: NewBook): Sql.OnlyReads (() => wanted new) := rule => cases

theorem orderedSteps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (catalogue: Origin) (copies: Nat) (wanted: Result Text Refusal):
    Sql.StepsCalling rule (() => orderedIf catalogue copies wanted) :=
  match wanted with
    | Err refused => cases
    | Ok isbn =>
      Sql.StepsCalling.callThenSql [call := () => looked catalogue isbn] [next := catalogued isbn copies] (answer =>
        cataloguedSteps writes isbn copies answer)

theorem addedSteps ∀ [rule: Library → Prop]
    (writes: Keeping rule)
    (catalogue: Origin) (new: NewBook):
    Sql.StepsCalling rule (() => added catalogue new) :=
  Sql.StepsCalling.bind
    [first := () => wanted new]
    [next := orderedIf catalogue new.copies]
    (Sql.StepsCalling.noCallsOrClock (wantedReads new rule))
    (orderedSteps writes catalogue new.copies)

theorem everyRequest ∀ [rule: Library → Prop]
    (served: Served rule)
    (catalogue: Origin) (request: Request) (library: Library) (way: Sql.Way) (now: Instant)
    (answers: Client.Answers) (before: rule library):
    Sql.keeps rule library way (Sql.outcomeCalling now answers (() => respond catalogue request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule library way (Sql.outcomeCalling now answers (() => answer ())))
    (error => before)
    (
      Route.handles (asked => Sql.keepsMapAnswerCalling (borrowedServed served library way now answers asked before)),
      Route.handles ((id, asked) =>
        Sql.keepsMapAnswerCalling (renewedServed served.writes library way now answers id asked before)),
      Route.handles (id => Sql.keepsMapAnswerCalling (returnedServed served.writes library way now answers id before)),
      Route.handles (asked =>
        Sql.keepsMapAnswerCalling (Sql.keepsWithCalls (reservedKeeps served.writes library way asked before))),
      Route.handles (member => Sql.keepsMapAnswerCalling (Sql.keepsWithCalls ((loansOfReads member).keeps before))),
      Route.handles (search => Sql.keepsMapAnswerCalling (Sql.keepsWithCalls ((foundReads search).keeps before))),
      Route.handles (on => before),
      Route.handles (new => (Sql.StepsCalling.mapAnswer (addedSteps served.writes catalogue new)).keeps before),
      ()
    )

theorem soundServed: Served Library.Sound := { writes = keepingSound, lends = borrowedKeeps }

-- The same with other requests between its steps.

--| One request, when it came, and what the catalogue answers while it is served.
type Arrived = { now: Instant, answers: Client.Answers, request: Request }

def serve (catalogue: Origin) (one: Arrived): () → {Sql Library} Result (Result Response ApiError) Text :=
  Sql.outcomeCalling one.now one.answers (() => respond catalogue one.request)

--| (a), (b), (f): whatever requests come, and however their steps fall between one another, no member has more than
--| five loans and no copy is lent twice.
theorem alwaysSound ∀ (catalogue: Origin) (library: Library) (turns: List (Sql.Turn Arrived)) (before: library.Sound):
    (Sql.mixed (serve catalogue) library turns).now.Sound :=
  Sql.everyMixtureKeeps Library.Sound
    (serve catalogue)
    library
    turns
    (one way now kept => everyRequest soundServed catalogue one.request now way one.now one.answers kept)
    before

--| A library that has lent nothing yet keeps the rules.
theorem soundAtStart: ({ members = [], books = [], copies = [], loans = [], reservations = [] }: Library).Sound :=
  (_ inA => Void.impossible inA, _ inA => Void.impossible inA, auto)
