-- What the runner does in the pretend world.
namespace Jobs.Proofs
import Jobs (..)
import Std (Bool, Effect, Eq, List, Nat)
import Std.Effect.AlwaysTreeOf (AlwaysCall)

-- How a job ends that has `left` tries, after `made` that failed.
def endingFrom (job: Job) (made left: Nat): Ending :=
  if job.failures < made + left then { tries = job.failures + 1, succeeded = True }
  else { tries = made + left, succeeded = False }

-- What a job's ending can be: as its line says, if nobody cancels it, and else no better than that.
type Ends (job: Job) (made left: Nat) (ending: Ending): Prop = {
  whole: job.cancelled = None → ending = endingFrom job made left,
  tries: ending.tries ≤ made + left,
  able: ending.succeeded → job.failures < made + left
}

-- What is true of running a job: how it ends, and how long it worked.
type Ran (job: Job) (made left: Nat) (before: World) (after: (World, Ending)): Prop = {
  ending: Ends job made left after.snd,
  worked: after.fst.worked + made * job.duration = before.worked + after.snd.tries * job.duration
}

theorem oneMade ∀ (job: Job) (made left: Nat) (ending: Ending)
    (ends: Ends job (made + 1) left ending)
    (again: made + 1 ≤ job.failures):
    Ends job made (Succ left) ending :=
  {
    whole = never =>
      calc _
        _ = endingFrom job (made + 1) left := ends.whole never
        _ = endingFrom job made (Succ left) := cases,
    tries = arithmetic,
    able = done => arithmetic [ends.able done]
  }

theorem runJobRan ∀ (world: World) (pauses: Pauses) (job: Job) (made pause left: Nat)
    (failed: made ≤ job.failures):
    Ran job made left world (simulate world (() => runJob pauses job made pause left)) :=
  match left with
    | 0 => { ending = { whole = never => cases, tries = arithmetic, able = cases }, worked = byComputing }
    | Succ left =>
      match stopped: job.isCancelled world.clock with
        | True => {
          ending = { whole = never => rewrite never at stopped then cases, tries = arithmetic, able = cases },
          worked = arithmetic
        }
        | False =>
          match again: made + 1 <= job.failures with
            | False =>
              let last: job.failures = made := arithmetic
              {
                ending = { whole = never => rewrite last then cases, tries = arithmetic, able = done => arithmetic },
                worked = arithmetic
              }
            | True =>
              let tried := (world.note (Trying job.name (made + 1))).work job.duration
              let failing := tried.note (Failed job.name (made + 1) "failure ${made + 1} of ${job.failures}")
              match more: left != 0 with
                | True =>
                  let paused := (failing.note (Pausing job.name pause)).wait pause
                  let ran := runJobRan paused pauses job (made + 1) (pauses.next pause) left again
                  { ending = oneMade job made left _ ran.ending again, worked = arithmetic }
                | False =>
                  let ran := runJobRan failing pauses job (made + 1) (pauses.next pause) left again
                  { ending = oneMade job made left _ ran.ending again, worked = arithmetic }

theorem pickPerm ∀ (first: Job) (others: List Job) (position: Nat):
    [(pick first others position).fst, ..(pick first others position).snd].Perm [first, ..others] :=
  match position, others with
    | Succ before, [second, ..more] => p =>
      let inner: (p (pick second more before).fst).toNat + (pick second more before).snd.occurrences p
        = (p second).toNat + more.occurrences p :=
        rewrite <- List.occurrencesCons _ _ p, <- List.occurrencesCons more second p then pickPerm second more before p
      rewrite repeatedly [List.occurrencesCons] then arithmetic
    | Zero, _ => p => byComputing
    | Succ _, [] => p => byComputing

-- The runner from each of its points on: when it has the time, the place in the queue, and the job's ending.
def onceOver (policy: Policy) (pauses: Pauses) (started: Nat) (picked: (Job, List Job)) (ending: Ending):
    {Clock, Log, Work} List Outcome :=
  let later := runQueue policy pauses picked.snd
  [{ job = picked.fst, started, ending }, ..later]

def onceChosen (policy: Policy) (pauses: Pauses) (first: Job) (others: List Job) (started position: Nat):
    {Clock, Log, Work} List Outcome :=
  let picked := pick first others position
  let ending := runJob pauses picked.fst 0 (Nat.min pauses.first pauses.longest) picked.fst.allowed
  onceOver policy pauses started picked ending

def onceStarted (policy: Policy) (pauses: Pauses) (first: Job) (others: List Job) (started: Nat):
    {Clock, Log, Work} List Outcome :=
  let position := policy started [first, ..others.takeWhile (.arrival <= started)]
  onceChosen policy pauses first others started position

-- Running a queue, a part at a time: the wait, the choice, the job, and the rest of the queue.
type Steps (world: World) (policy: Policy) (pauses: Pauses) (first: Job) (others: List Job) = {
  begun: (World, Nat),
  chosen: (World, Nat),
  picked: (Job, List Job),
  ran: (World, Ending),
  later: (World, List Outcome),
  isBegun: begun = simulate world (() => waitUntil first.arrival),
  isChosen: chosen = simulate begun.fst (() => policy begun.snd [first, ..others.takeWhile (.arrival <= begun.snd)]),
  isPicked: picked = pick first others chosen.snd,
  isRan: ran
    = simulate chosen.fst (() => runJob pauses picked.fst 0 (Nat.min pauses.first pauses.longest) picked.fst.allowed),
  isLater: later = simulate ran.fst (() => runQueue policy pauses picked.snd),
  result: simulate world (() => runQueue policy pauses [first, ..others])
    = (later.fst, [{ job = picked.fst, started = begun.snd, ending = ran.snd }, ..later.snd])
}

def steps (world: World) (policy: Policy) (pauses: Pauses) (first: Job) (others: List Job):
    Steps world policy pauses first others :=
  let begun := simulate world (() => waitUntil first.arrival)
  let ready := [first, ..others.takeWhile (.arrival <= begun.snd)]
  let chosen := simulate begun.fst (() => policy begun.snd ready)
  let picked := pick first others chosen.snd
  let running := () => runJob pauses picked.fst 0 (Nat.min pauses.first pauses.longest) picked.fst.allowed
  let ran := simulate chosen.fst running
  let later := simulate ran.fst (() => runQueue policy pauses picked.snd)
  {
    begun,
    chosen,
    picked,
    ran,
    later,
    isBegun = byComputing,
    isChosen = byComputing,
    isPicked = byComputing,
    isRan = byComputing,
    isLater = byComputing,
    result = calc simulate world (() => runQueue policy pauses [first, ..others])
      _ = simulate world (() => onceStarted policy pauses first others (waitUntil first.arrival)) :=
        rewrite runQueue.unfold policy pauses [first, ..others]
      _ = simulate begun.fst (() => onceStarted policy pauses first others begun.snd) :=
        simulateThen world (() => waitUntil first.arrival) (onceStarted policy pauses first others)
      _ = simulate chosen.fst (() => onceChosen policy pauses first others begun.snd chosen.snd) :=
        simulateThen begun.fst (() => policy begun.snd ready) (onceChosen policy pauses first others begun.snd)
      _ = simulate ran.fst (() => onceOver policy pauses begun.snd picked ran.snd) :=
        simulateThen chosen.fst running (onceOver policy pauses begun.snd picked)
      _ = (later.fst, [{ job = picked.fst, started = begun.snd, ending = ran.snd }, ..later.snd]) :=
        simulateThen ran.fst (() => runQueue policy pauses picked.snd) (more =>
          [{ job = picked.fst, started = begun.snd, ending = ran.snd }, ..more])
  }

-- Every job is there once, and ends as its line in the file says; the work done is the tries.
type Served (queue: List Job) (before: World) (after: (World, List Outcome)): Prop = {
  once: (after.snd.map .job).Perm queue,
  endings: ∀ (outcome ∈ after.snd) => Ends outcome.job 0 outcome.job.allowed outcome.ending,
  worked: after.fst.worked = before.worked + after.snd.sumBy (outcome => outcome.ending.tries * outcome.job.duration)
}

-- A policy can only log, so it works nothing.
theorem logWorksNothingTree ∀ (world: World) (prog: () → {Log} a)
    (tree: Effect.AlwaysTree (_ => Unit) (prog ())):
    (simulate world (() => prog ())).fst.worked = world.worked :=
  match reify prog with
    | return _ => byComputing
    | Log.say event, rest =>
      match tree with
        | AlwaysCall later => logWorksNothingTree (world.note event) (() => rest ()) (later ())

theorem logWorksNothing ∀ (world: World) (prog: () → {Log} a):
    (simulate world (() => prog ())).fst.worked = world.worked :=
  logWorksNothingTree world prog (Effect.Always.tree (_ => Unit) (prog ()) (Effect.alwaysUnit (prog ())))

theorem waitWorked ∀ (world: World) (time: Nat): (simulate world (() => waitUntil time)).fst.worked = world.worked :=
  cases

theorem queueServed ∀ (world: World) (policy: Policy) (pauses: Pauses) (queue: List Job) (size: Nat)
    (sized: queue.length = size):
    Served queue world (simulate world (() => runQueue policy pauses queue)) :=
  match queue, size with
    | [], _ => { once = p => byComputing, endings = outcome none => none.impossible, worked = arithmetic }
    | [first, ..others], Succ size =>
      let run := steps world policy pauses first others
      let shorter: run.picked.snd.length = size := calc _
        _ = (pick first others run.chosen.snd).snd.length := rewrite run.isPicked
        _ = others.length := pickLength first others run.chosen.snd
        _ = size := arithmetic
      let rest: Served run.picked.snd run.ran.fst run.later :=
        rewrite run.isLater then queueServed run.ran.fst policy pauses run.picked.snd size shorter
      let ran: Ran run.picked.fst 0 run.picked.fst.allowed run.chosen.fst run.ran :=
        rewrite run.isRan then runJobRan run.chosen.fst pauses run.picked.fst 0 _ run.picked.fst.allowed arithmetic
      let same: [run.picked.fst, ..run.picked.snd].Perm [first, ..others] :=
        rewrite run.isPicked then pickPerm first others run.chosen.snd
      let waited: run.begun.fst.worked = world.worked := rewrite run.isBegun then waitWorked world first.arrival
      let chose: run.chosen.fst.worked = run.begun.fst.worked :=
        rewrite run.isChosen then logWorksNothing run.begun.fst _
      rewrite run.result then
        {
          once = p =>
            calc [run.picked.fst, ..run.later.snd.map .job].occurrences p
              _ = (p run.picked.fst).toNat + (run.later.snd.map .job).occurrences p := List.occurrencesCons _ _ p
              _ = (p run.picked.fst).toNat + run.picked.snd.occurrences p :=
                Eq.cong (n => (p run.picked.fst).toNat + n) (rest.once p)
              _ = [run.picked.fst, ..run.picked.snd].occurrences p := (List.occurrencesCons _ _ p).flipped
              _ = [first, ..others].occurrences p := same p,
          endings = outcome found =>
            match found with
              | Inl this => rewrite <- this then ran.ending
              | Inr later => rest.endings outcome later,
          worked =
            let work := (outcome: Outcome) => outcome.ending.tries * outcome.job.duration
            let this: Outcome := { job = run.picked.fst, started = run.begun.snd, ending = run.ran.snd }
            let whole: [this, ..run.later.snd].sumBy work = work this + run.later.snd.sumBy work :=
              List.sumByCons _ _ work
            calc run.later.fst.worked
              _ = world.worked + (work this + run.later.snd.sumBy work) := arithmetic
              _ = world.worked + [this, ..run.later.snd].sumBy work := Eq.cong (n => world.worked + n) whole.flipped
        }
