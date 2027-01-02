-- The promises of Jobs.Spec, kept.
namespace Jobs.Proofs
import Jobs (..)
import Jobs.Spec (..)
import Std (Eq, List)

theorem jobsServed ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job):
    Served (jobs.sortOn .arrival) {} (ran policy pauses jobs) :=
  queueServed {} policy pauses (jobs.sortOn .arrival) _ byComputing

theorem jobsOnce ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job):
    ((outcomes policy pauses jobs).map .job).Perm jobs :=
  List.permTrans _ _ _ (jobsServed policy pauses jobs).once (List.sortOnPerm jobs .arrival)

theorem everyJobOnce: EveryJobOnce := policy pauses jobs job =>
  List.countPerm _ _ (jobsOnce policy pauses jobs) (== job)

theorem noTryTooMany: NoTryTooMany := policy pauses jobs outcome found =>
  ((jobsServed policy pauses jobs).endings outcome found).tries

theorem timesNeverGoDown: TimesNeverGoDown := policy pauses jobs =>
  simulateOrdered {} (() => runJobs policy pauses jobs) ()

theorem clockAddsUp: ClockAddsUp := policy pauses jobs =>
  Both (arithmetic [(simulateLater {} (() => runJobs policy pauses jobs)).clock]) (jobsServed policy pauses jobs).worked

theorem succeedsIfItCan: SucceedsIfItCan := policy pauses jobs outcome found =>
  let ends := (jobsServed policy pauses jobs).endings outcome found
  Both (never => rewrite ends.whole never then cases) ends.able

theorem budgetChangesNothing: BudgetChangesNothing := policy pauses jobs budget enough =>
  budgetEnough {} budget (() => runJobs policy pauses jobs) enough

theorem filterPerm ∀ (xs ys: List a) (same: xs.Perm ys) (keep: a → Bool): (xs.filter keep).Perm (ys.filter keep) := p =>
  rewrite List.occurrencesFilter xs keep p, List.occurrencesFilter ys keep p then same (x => p x && keep x)

def canSucceed (job: Job): Bool := job.cancelled == None && job.failures < job.allowed

theorem succeededAre ∀ (policy: Policy) (pauses: Pauses) (jobs: List Job):
    (succeeded policy pauses jobs).Perm (jobs.filter canSucceed) :=
  let results := outcomes policy pauses jobs
  let same: results.filter (outcome => outcome.job.cancelled == None && outcome.ending.succeeded)
    = results.filter (outcome => canSucceed outcome.job) :=
    List.filterCongMem results _ _ (outcome found =>
      let ends := (jobsServed policy pauses jobs).endings outcome found
      match never: outcome.job.cancelled with
        | None => rewrite ends.whole never then cases
        | Some _ => byComputing)
  let moved: succeeded policy pauses jobs = (results.map .job).filter canSucceed := calc _
    _ = (results.filter (outcome => canSucceed outcome.job)).map .job := Eq.cong (.map .job) same
    _ = (results.map .job).filter canSucceed := (List.filterOfMap results _ _).flipped
  rewrite moved then filterPerm _ _ (jobsOnce policy pauses jobs) _

theorem policyDoesNotDecide: PolicyDoesNotDecide := one other pauses jobs =>
  List.permTrans _ _ _ (succeededAre one pauses jobs) (List.permSym _ _ (succeededAre other pauses jobs))
