namespace Shop.Every

-- What holds of the whole service, whatever is asked of it and whatever the weather API answers.
import Std (Clock, Http, Instant, Nat, Option, Sql, Text)
import Std.Http (Client, Origin, Request, Route)
import Shop.Api (Api, Days)
import Shop.Store (Hires, Shop)
import Shop.Store (..)
import Shop.Service (..)
import Shop.Proofs (..)
import Shop.Handlers (..)
import Shop.Weather (high)

--| Looking for free bikes changes nothing, whatever the weather API answers.
theorem freeSteps ∀ [rule: Shop → Prop] (weather: Origin) (days: Days):
    Sql.StepsCalling rule (() => free weather days) :=
  match days.from, days.to with
    | Some from, Some to => answers made now way kept =>
      match (freeOn from to).reading.means way now with
        | [] => byComputing
        | [first, ..rest] =>
          Sql.StepsCalling.callNoClock
            [call := () => high weather from]
            [next := withWeather [first, ..rest]]
            (_ _ _ => byComputing)
            answers
            made
    | Some _, None => _ _ => .impossible
    | None, _ => _ _ => .impossible

theorem listedReads ∀ (request: Request) (after: Option Text): Sql.OnlyReads (() => forStaff request (listed after)) :=
  rule => cases then Sql.Steps.transaction cases

--| Whatever is asked, the service keeps any rule that its three writes keep.
theorem everyRequest ∀ [rule: Shop → Prop] (weather: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers) (before: rule shop)
    (hires: HireKeeps rule shop) (backs: ∀ (id: Nat) => (giveBack id).Keeps rule)
    (moves: MoveKeeps rule shop):
    Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => respond weather request)) :=
  Http.Routes.everyHandler _ request
    (answer => Sql.keeps rule shop way (Sql.outcomeCalling now answers (() => answer ())))
    (error => before)
    (
      Route.handles (new => hiredKeeps shop way now answers new before hires),
      Route.handles (days => (Sql.StepsCalling.mapAnswer (freeSteps weather days)).keeps before),
      Route.handles ((id, change) =>
        Sql.keepsMapAnswerCalling
          (Sql.keepsWithCalls (changedKeeps shop way request id change before (backs id) moves))),
      Route.handles (after =>
        Sql.keepsMapAnswerCalling (Sql.keepsWithCalls ((listedReads request after).keeps before))),
      ()
    )

--| No request makes two open hires of one bike share a day, whatever the weather API answers.
theorem neverTwice ∀ (weather: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: Sound shop):
    Sql.keeps (shop => Sound shop) shop way (Sql.outcomeCalling now answers (() => respond weather request)) :=
  everyRequest weather request shop way now answers before
    (hires := after bike customer phone starts ends id none done =>
      hireSound shop after bike customer phone starts ends id before none done)
    (backs := giveBackSound)
    (moves := after id hired starts ends there its none done =>
      moveSound shop after id hired starts ends before there its none done)

--| No request opens a hire that is over, or takes it away.
theorem staysReturned ∀ (gone: Nat) (weather: Origin) (request: Request) (shop: Shop) (way: Sql.Way)
    (now: Instant) (answers: Client.Answers)
    (before: OverIn gone shop):
    Sql.keeps (OverIn gone) shop way (Sql.outcomeCalling now answers (() => respond weather request)) :=
  everyRequest weather request shop way now answers before
    (hires := after bike customer phone starts ends id _ done =>
      hireBack gone shop after bike customer phone starts ends id before done)
    (backs := giveBackBack gone)
    (moves := after id _ starts ends _ _ _ done => moveBack gone id starts ends shop after before done)
