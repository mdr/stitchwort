--| What a `GET` leaves alone, and what the service answers.
namespace Lending.Looking
import Lending.Api (..)
import Lending.Api (Api)
import Lending.Model (..)
import Lending.Proofs (..)
import Lending.Service (..)
import Std (Clock, Http, Instant, Result, Sql, Throw)
import Std.Http (Client, Origin, Request, Route)
import Std.Http.Method (Get)

--| (d) A `GET` keeps every rule there is, so it changes nothing.
theorem lookingKeeps ∀ (rule: Library → Prop) (catalogue: Origin) (request: Request) (library: Library) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (looking: request.method = Get) (before: rule library):
    Sql.keeps rule library way (Sql.outcomeCalling now answers (() => respond catalogue request)) :=
  Http.Routes.everyRespond _ request
    (answer => Sql.keeps rule library way (Sql.outcomeCalling now answers (() => answer ())))
    before
    (allowed => before)
    (
      Route.skips _ _ _ (rewrite looking),
      Route.skips _ _ _ (rewrite looking),
      Route.skips _ _ _ (rewrite looking),
      Route.skips _ _ _ (rewrite looking),
      Route.onKeeps _ _ _ _ _
        (member => Sql.keepsMapAnswerCalling (Sql.keepsWithCalls ((loansOfReads member).keeps before)))
        (error bad => before),
      Route.onKeeps _ _ _ _ _
        (search => Sql.keepsMapAnswerCalling (Sql.keepsWithCalls ((foundReads search).keeps before)))
        (error bad => before),
      Route.onKeeps _ _ _ _ _ (on => before) (error bad => before),
      Route.skips _ _ _ (rewrite looking),
      ()
    )

--| On its own, a `GET` leaves the library as it was.
theorem lookingChangesNothing ∀ (catalogue: Origin) (request: Request) (library: Library) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (looking: request.method = Get):
    Sql.keeps (left => left = library) library way (Sql.outcomeCalling now answers (() => respond catalogue request)) :=
  lookingKeeps (left => left = library) catalogue request library way now answers looking byComputing

-- (c) What a handler gives is answered with a status that its line of the API has, and no other.

theorem borrowStatus ∀ (given: Result LoanView Refusal): (Api.borrow.write given).status.code ∈ [201, 409] := cases
theorem renewStatus ∀ (given: Result LoanView Refusal): (Api.renew.write given).status.code ∈ [200, 409] := cases
theorem returnStatus ∀ (given: Result Returned Refusal): (Api.giveBack.write given).status.code ∈ [200, 409] := cases
theorem reserveStatus ∀ (given: Result ReservationView Refusal): (Api.reserve.write given).status.code ∈ [201, 409] :=
  cases
theorem addStatus ∀ (given: Result BookView Refusal): (Api.add.write given).status.code ∈ [201, 409] := cases
