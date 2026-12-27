namespace Shop.Worker

-- The worker beside the service: it writes to the reminders and never to the hires.
import Std (Bool, Clock, Date, Http, Instant, List, Nat, Option, Result, Sql)
import Std.Http (Client, Origin, Problem, Request)
import Std.Http.Problem (NotSent)
import Std.Sql.Clash (Taken)
import Shop.Store (Hired, Hires, Progress, Reminder, Reminders, Shop)
import Shop.Store (..)
import Shop.Reminders (
  Refused,
  Sent,
  askBird,
  patience,
  noteDue,
  note,
  remind,
  answered,
  round,
  settle,
  firstTried,
  written,
  waiting
)
import Shop.Every (neverTwice, staysReturned)
import Shop.Proofs (OverIn, Sound)
import Shop.Service (respond)

--| A rule that only looks at the hires.
def OfHires (rule: Shop → Prop): Prop := ∀ (one other: Shop) => one.hires = other.hires → rule one → rule other

theorem settleKeeps ∀ [rule: Shop → Prop]
    (of: OfHires rule)
    (hire: Nat) (standing: Progress):
    (settle hire standing).Keeps rule :=
  shop after before done => of shop after (rewrite (settle hire standing).savedIs shop after done) before

theorem triedKeeps ∀ [rule: Shop → Prop]
    (of: OfHires rule)
    (hire: Nat) (tried: Option Instant):
    (firstTried hire tried).Keeps rule :=
  shop after before done => of shop after (rewrite (firstTried hire tried).savedIs shop after done) before

theorem insertKeeps ∀ [rule: Shop → Prop]
    (of: OfHires rule) (reminder: Reminder):
    (Reminders.table.insert reminder).Keeps rule :=
  shop after before done => of shop after (rewrite (Reminders.table.insert reminder).savedIs shop after done) before

theorem noteSteps ∀ [r: Type] [rule: Shop → Prop]
    (of: OfHires rule) (hired: Hired):
    Sql.Steps [r := r] rule (() => note hired) :=
  now kept =>
    (insertKeeps of (written hired)).step kept
      (saved := byComputing)
      (refused := (match
        | Taken _ => byComputing
        | _ => .impossible))

theorem noteDueSteps ∀ [rule: Shop → Prop]
    (of: OfHires rule) (today: Date):
    Sql.WorkerSteps rule (() => noteDue today) :=
  answers made now way kept =>
    Sql.WorkerSteps.forEach (hired => Sql.WorkerSteps.onlySql (noteSteps of hired)) answers made

theorem answeredSteps ∀ [r: Type] [rule: Shop → Prop]
    (of: OfHires rule)
    (reminder: Reminder) (answer: Result Sent Problem):
    Sql.Steps [r := r] rule (() => answered reminder answer) :=
  match answer with
    | Ok _ => now kept =>
      (settleKeeps of reminder.hire Accepted).step kept (saved := byComputing) (refused := _ => .impossible)
    | Err (NotSent _ _) =>
      match reminder.tried == None with
        | True => now kept =>
          (triedKeeps of reminder.hire None).step kept (saved := byComputing) (refused := _ => .impossible)
        | False => byComputing
    | Err (Problem.Refused response asked) =>
      match (Problem.Refused response asked).refusedWith Http.Status.unprocessable Refused with
        | Ok _ => now kept =>
          (settleKeeps of reminder.hire Progress.Refused).step kept (saved := byComputing) (refused := _ => .impossible)
        | Err _ => byComputing
    | Err (Problem.BadCall _ _) => byComputing
    | Err (Problem.NoAnswer _ _) => byComputing
    | Err (Problem.Misread _) => byComputing

theorem askedSteps ∀ [rule: Shop → Prop]
    (of: OfHires rule)
    (api: Origin) (reminder: Reminder):
    Sql.WorkerSteps rule (() => answered reminder (askBird api reminder)) :=
  Sql.WorkerSteps.call [call := () => askBird api reminder] [next := answered reminder] (answer =>
    Sql.WorkerSteps.onlySql (answeredSteps of reminder answer))

theorem remindSteps ∀ [rule: Shop → Prop]
    (of: OfHires rule)
    (api: Origin) (reminder: Reminder):
    Sql.WorkerSteps rule (() => remind api reminder) :=
  answers made time =>
    match tried: reminder.tried with
      | None =>
        match time.date > reminder.until with
          | True => now kept =>
            (settleKeeps of reminder.hire Unsure).step kept (saved := byComputing) (refused := _ => .impossible)
          | False => now kept =>
            (triedKeeps of reminder.hire (Some time)).step kept
              (saved := askedSteps of api reminder answers made)
              (refused := _ => .impossible)
      | Some first =>
        match time.since first > patience with
          | True => now kept =>
            (settleKeeps of reminder.hire Unsure).step kept (saved := byComputing) (refused := _ => .impossible)
          | False => askedSteps of api reminder answers made

theorem roundSteps ∀ [rule: Shop → Prop] (of: OfHires rule) (api: Origin): Sql.WorkerSteps rule (() => round api) :=
  answers made time =>
    Sql.WorkerSteps.bind
      [first := () => noteDue time.date]
      [next := _ => waiting.fetch.filterMap (remind api)]
      (noteDueSteps of time.date)
      (_ answers made now way kept => Sql.WorkerSteps.filterMap (reminder => remindSteps of api reminder) answers made)
      answers
      made

--| Something the shop does: the service answers a request, or the worker goes round once.
type Doing =
  | Serving (now: Instant) (weather: Client.Answers) (request: Request)
  | Working (now: Instant) (bird: Client.Answers)

def play (weather api: Origin) (what: Doing) (): {Sql Shop} () := match what with
  | Serving now answers request =>
    let _ := Sql.outcomeCalling now answers (() => respond weather request) ()
    ()
  | Working now answers =>
    let _ := Sql.workerOutcome now answers (() => round api) ()
    ()

theorem soundOfHires: OfHires (shop => Sound shop) := one other same before =>
  let rows: Hires.table.rows one = Hires.table.rows other := same
  { apart = rewrite <- same then before.apart, keyed = rewrite <- rows then before.keyed }

theorem overInOfHires ∀ (gone: Nat): OfHires (OverIn gone) := one other same before => rewrite <- same then before

--| However many requests and rounds there are, and however their steps fall between one another, no two open hires
--| of one bike share a day.
theorem wholeNeverTwice ∀ (weather api: Origin) (shop: Shop) (turns: List (Sql.Turn Doing))
    (before: Sound shop):
    Sound (Sql.mixed (play weather api) shop turns).now :=
  Sql.everyMixtureKeeps
    (shop => Sound shop)
    (play weather api)
    shop
    turns
    (what way now kept =>
      match what with
        | Serving time answers request => Sql.keepsMap (_ => ()) (neverTwice weather request now way time answers kept)
        | Working time answers =>
          Sql.keepsMap
            (_ => ())
            (Sql.WorkerSteps.keeps [rule := (shop => Sound shop)] (roundSteps soundOfHires api) kept))
    before

--| And a hire that is over stays over.
theorem wholeStaysReturned ∀ (gone: Nat) (weather api: Origin) (shop: Shop) (turns: List (Sql.Turn Doing))
    (before: OverIn gone shop):
    OverIn gone (Sql.mixed (play weather api) shop turns).now :=
  Sql.everyMixtureKeeps
    (OverIn gone)
    (play weather api)
    shop
    turns
    (what way now kept =>
      match what with
        | Serving time answers request =>
          Sql.keepsMap (_ => ()) (staysReturned gone weather request now way time answers kept)
        | Working time answers => Sql.keepsMap (_ => ()) ((roundSteps (overInOfHires gone) api).keeps kept))
    before
