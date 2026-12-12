--| The trail search returns what the reference search does, and gives back the store it was given,
--| equal as a record: P4 of docs/reviews/SW-6614-array-solver-statements.md. The theorems about
--| search are proved for `searchCopy`; these carry them to the functions that run.

namespace Aoc.Common.Solver.Trail
import Aoc.Common.Solver (..)
import Aoc.Common.Solver (Propagation)
import Aoc.Common (Pruning)
import Std (Array, Eq, List, Nat, Option, Set)

-- Undoing a write

--| Writing back what `getOr` found undoes a `set`, in range or past the end.
theorem listSetBack ∀ (xs: List a) (i: Nat) (v d: a): List.set (List.set xs i v) i (List.getOr xs i d) = xs :=
  match xs, i with
    | [], i => byComputing
    | [x, ..rest], Zero => byComputing
    | [x, ..rest], Succ i => Eq.cong (Cons x) (listSetBack rest i v d)

theorem arraySetBack ∀ (cells: Array a) (i: Nat) (v d: a): (cells.set i v).set i (cells.getOr i d) = cells :=
  match cells with | { toList = xs } => Eq.cong (ys => ({ toList = ys }: Array a)) (listSetBack xs i v d)

theorem unwindZero ∀ [auto ordD: Ord d] (cells: Array (Cell d)) (trail: List (Nat, Cell d)):
    Store.unwind cells trail 0 = (cells, trail) :=
  byComputing

theorem unwindNil ∀ [auto ordD: Ord d] (cells: Array (Cell d)) (count: Nat):
    Store.unwind cells [] count = (cells, []) :=
  match count with
    | Zero => byComputing
    | Succ _ => byComputing

--| Unwinding `m + n` entries is unwinding `m`, then `n` more.
theorem unwindAdd ∀ [auto ordD: Ord d] (cells: Array (Cell d)) (trail: List (Nat, Cell d)) (m n: Nat):
    Store.unwind cells trail (m + n)
      = Store.unwind (Store.unwind cells trail m).fst (Store.unwind cells trail m).snd n :=
  match m, trail with
    | Zero, trail => byComputing
    | Succ m, [] => rewrite unwindNil cells (Succ m + n), unwindNil cells n
    | Succ m, [(number, old), ..rest] => unwindAdd (cells.set number old) rest m n

-- Stores that undo to another

--| `newer` is `older` after writes that logged themselves: unwinding the entries logged since
--| gives `older`'s cells and trail back.
def Store.Rewinds [auto ordV: Ord v] [auto ordD: Ord d] (older newer: Store v d): Prop :=
  newer.index = older.index
    ∧ ∃ (added: Nat) => newer.logged = older.logged + added
      ∧ Store.unwind newer.cells newer.trail added = (older.cells, older.trail)

theorem rewindsRefl ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d): store.Rewinds store :=
  (byComputing, (0, (Nat.addZero store.logged).flipped, unwindZero store.cells store.trail))

theorem rewindsTrans ∀ [auto ordV: Ord v] [auto ordD: Ord d] (first second third: Store v d)
    (early: first.Rewinds second) (late: second.Rewinds third):
    first.Rewinds third :=
  let (sameIndex, (k1, (logged1, unwound1))) := early
  let (laterIndex, (k2, (logged2, unwound2))) := late
  (
    Eq.trans laterIndex sameIndex,
    (k2 + k1, arithmetic, rewrite unwindAdd third.cells third.trail k2 k1, unwound2 then unwound1)
  )

--| Undoing to the mark of a store it rewinds to gives that store back, as a record.
theorem undoToRewound ∀ [auto ordV: Ord v] [auto ordD: Ord d] (older newer: Store v d) (rewinds: older.Rewinds newer):
    newer.undoTo older.mark = older :=
  match older, newer with
    | {
        index = oldIndex,
        cells = oldCells,
        unbounded = oldUnbounded,
        size = oldSize,
        trail = oldTrail,
        logged = oldLogged
      }, { index, cells, unbounded, size, trail, logged } =>
      let (sameIndex, (added, (moreLogged, unwound))) := rewinds
      let back: logged - oldLogged = added := arithmetic
      rewrite back, unwound, sameIndex

--| A pruning writes at most one cell, and logs what it overwrote.
theorem stepRewinds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d):
    store.Rewinds (store.step pruning).fst :=
  match numbered: store.index.number pruning.variable with
    | None => rewindsRefl store
    | Some number =>
      match store with
        | { index, cells, unbounded, size, trail, logged } =>
          let same := rewindsRefl { index, cells, unbounded, size, trail, logged }
          match oldIs: cells.getOr number Absent with
            | Absent => same
            | Open =>
              match pruning.keeps Open with
                | None => same
                | Some kept =>
                  match kept.isEmpty with
                    | True => same
                    | False =>
                      let back: (cells.set number (Within kept)).set number Open = cells :=
                        rewrite oldIs at arraySetBack cells number (Within kept) Absent
                      rewrite oldIs then (byComputing, (1, byComputing, rewrite back))
            | Within before =>
              match pruning.keeps (Within before) with
                | None => same
                | Some kept =>
                  match kept.isEmpty with
                    | True => same
                    | False =>
                      rewrite oldIs then
                        match kept.size == before.size with
                          | True => same
                          | False =>
                            let back: (cells.set number (Within kept)).set number (Within before) = cells :=
                              rewrite oldIs at arraySetBack cells number (Within kept) Absent
                            (byComputing, (1, byComputing, rewrite back))

--| A pruning that would empty its variable writes nothing.
theorem stepEmptied ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d) (pruning: Pruning v d)
    (emptied: (store.step pruning).snd = Emptied):
    (store.step pruning).fst = store :=
  match store.index.number pruning.variable with
    | Some number =>
      match store with
        | { index, cells, unbounded, size, trail, logged } =>
          match oldIs: cells.getOr number Absent with
            | Open =>
              match pruning.keeps Open with
                | Some kept =>
                  match kept.isEmpty with
                    | True => byComputing
                    | False => rewrite oldIs at emptied then cases
            | Within before =>
              match pruning.keeps (Within before) with
                | Some kept =>
                  match kept.isEmpty with
                    | True => byComputing
                    | False =>
                      rewrite oldIs at emptied then
                        match kept.size == before.size with
                          | False => cases

theorem applyAllRewinds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (store: Store v d)
    (prunings: List (Pruning v d)) (narrowed: List v):
    store.Rewinds (store.applyAllKeeping prunings (narrowed := narrowed)).fst :=
  match prunings with
    | [] => rewindsRefl store
    | [pruning, ..rest] =>
      let first := stepRewinds store pruning
      match stepped: store.step pruning with
        | (next, Emptied) => first
        | (next, Narrowed) | (next, Unchanged) => rewindsTrans store next _ first (applyAllRewinds next rest _)

--| Propagation, failing or not, only adds to the trail. By induction along `propagateKeeping`:
--| each propagator's prunings rewind (`applyAllRewinds`), and rewinding is transitive.
theorem propagateRewinds ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d) (before: Store.Mark):
    store.Rewinds (network.propagateKeeping agenda store before).fst :=
  match induct (network.propagateKeeping agenda store before) with
    | eqNone queued current mark _ => rewindsRefl current
    | eqAlt2None queued current mark _ _ _ _ ih => ih
    | eqAlt2SomeAlt1 queued current mark key _ _ entry _ next _ ran | eqAlt2SomeAlt2IfFalseIfTrueIfFalseIfFalse queued current mark key _ _ entry _ next _ ran _ _ _ _ | eqAlt2SomeAlt2IfFalseIfFalse queued current mark key _ _ entry _ next _ ran _ _ =>
      rewrite ran at applyAllRewinds current (entry.propagator.run current (queued.changed.getOr key Set.empty)) []
    | eqAlt2SomeAlt2IfTrue queued current mark key _ _ entry _ next _ ran _ ih | eqAlt2SomeAlt2IfFalseIfTrueIfTrue queued current mark key _ _ entry _ next _ ran _ _ _ ih | eqAlt2SomeAlt2IfFalseIfTrueIfFalseIfTrue queued current mark key _ _ entry _ next _ ran _ _ _ _ ih =>
      let applied := applyAllRewinds current (entry.propagator.run current (queued.changed.getOr key Set.empty)) []
      rewindsTrans current next _ (rewrite ran at applied then applied) ih

--| Propagation that doesn't fail gives back the mark of the store it ends in, when it was given
--| its store's.
theorem propagateMark ∀ [auto ordV: Ord v] [auto ordD: Ord d] (network: Propagation.Network v d)
    (agenda: Propagation.Agenda v) (store: Store v d) (before: Store.Mark)
    (start: before = store.mark)
    (succeeded: (network.propagateKeeping agenda store before).snd.snd = None):
    (network.propagateKeeping agenda store before).snd.fst = (network.propagateKeeping agenda store before).fst.mark :=
  match induct (network.propagateKeeping agenda store before) with
    | eqNone queued current mark _ => start
    | eqAlt2None queued current mark _ _ _ _ ih => ih start succeeded
    | eqAlt2SomeAlt1 queued current mark _ _ _ _ _ _ _ _ => cases
    | eqAlt2SomeAlt2IfTrue queued current mark _ _ _ _ _ _ _ _ _ ih | eqAlt2SomeAlt2IfFalseIfTrueIfTrue queued current mark _ _ _ _ _ _ _ _ _ _ _ ih | eqAlt2SomeAlt2IfFalseIfTrueIfFalseIfTrue queued current mark _ _ _ _ _ _ _ _ _ _ _ _ ih =>
      ih byComputing succeeded
    | eqAlt2SomeAlt2IfFalseIfTrueIfFalseIfFalse queued current mark _ _ _ _ _ _ _ _ _ _ _ _ | eqAlt2SomeAlt2IfFalseIfFalse queued current mark _ _ _ _ _ _ _ _ _ _ =>
      byComputing

-- Search

theorem pairEta ∀ (pair: (a, b)): (pair.fst, pair.snd) = pair := match pair with | (first, second) => byComputing

--| A fold that carries a value each step gives back is the fold without it.
theorem foldKeepsFirst ∀ (first: s) (values: List a) (found: b) (unbounded: c)
    (stepTrail: (s, b, c) → a → (s, b, c)) (stepCopy: (b, c) → a → (b, c))
    (each: ∀ (found: b) (unbounded: c) (value: a) => stepTrail (first, found, unbounded) value
      = (first, stepCopy (found, unbounded) value)):
    values.foldLeft (first, found, unbounded) stepTrail = (first, values.foldLeft (found, unbounded) stepCopy) :=
  match values with
    | [] => byComputing
    | [value, ..rest] =>
      rewrite each found unbounded value then
        match stepCopy (found, unbounded) value with
          | (more, alsoUnbounded) => foldKeepsFirst first rest more alsoUnbounded stepTrail stepCopy each

--| The trail search finds what the reference search finds and gives back the store it was given,
--| equal as a record, on every path: P4's inner lemma. By induction on the pending variables, as
--| the searches recurse. Propagation and each branch's pruning only add entries to the trail
--| (`Store.Rewinds`), so undoing to a mark restores the store taken there (`undoToRewound`), and
--| every branch starts from the store propagation gave, as the reference's do.
theorem searchTrailCopies ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (network: Propagation.Network v d) (limit: Option Nat) (order: Branching v) (pending: Set v)
    (agenda: Propagation.Agenda v) (store: Store v d):
    problem.searchTrail network limit order pending agenda store store.mark
      = (store, problem.searchCopy network limit order pending agenda store)
    decreasing pending.size
:=
  match zero: limit == Some 0 with
    | True =>
      rewrite ConstraintProblem.searchTrail.eq.ifTrue problem network limit order pending agenda store store.mark zero,
          ConstraintProblem.searchCopy.eq.ifTrue problem network limit order pending agenda store zero
    | False =>
      let rewinds := propagateRewinds network agenda store store.mark
      match ran: network.propagateKeeping agenda store store.mark with
        | (failed, failedMark, Some failure) =>
          let propagated: network.propagate agenda store = Err failure :=
            Propagation.Network.propagate.eq.alt2 network agenda store failed failedMark failure ran
          rewrite ConstraintProblem.searchTrail.eq.ifFalse.alt1 problem network limit order pending agenda store
                  store.mark zero failed failedMark failure ran,
              ConstraintProblem.searchCopy.eq.ifFalse.err problem network limit order pending agenda store zero failure
                  propagated,
              undoToRewound store failed rewinds
        | (narrowed, branch, None) =>
          let propagated: network.propagate agenda store = Ok narrowed :=
            Propagation.Network.propagate.eq.alt1 network agenda store narrowed branch ran
          let marked: branch = narrowed.mark :=
            rewrite ran at propagateMark network agenda store store.mark byComputing (rewrite ran)
          let restored: narrowed.undoTo store.mark = store := undoToRewound store narrowed rewinds
          match picked: narrowed.pick pending order with
            | None =>
              match leaf: problem.atLeaf narrowed pending with
                | (found, unbounded) =>
                  rewrite ConstraintProblem.searchTrail.eq.ifFalse.alt2.none.alt1 problem network limit order pending
                          agenda store store.mark zero narrowed branch ran picked found unbounded leaf,
                      ConstraintProblem.searchCopy.eq.ifFalse.ok.none problem network limit order pending agenda store
                          zero narrowed propagated picked,
                      restored,
                      leaf
            | Some (chosen, later, candidates) =>
              match present: chosen ∈ pending with
                | False =>
                  rewrite ConstraintProblem.searchTrail.eq.ifFalse.alt2.alt2.false problem network limit order pending
                          agenda store store.mark zero narrowed branch ran chosen later candidates picked present,
                      ConstraintProblem.searchCopy.eq.ifFalse.ok.alt2.ifFalse problem network limit order pending agenda
                          store zero narrowed propagated chosen later candidates picked present,
                      restored
                | True =>
                  rewrite ConstraintProblem.searchTrail.eq.ifFalse.alt2.alt2.true problem network limit order pending
                          agenda store store.mark zero narrowed branch ran chosen later candidates picked present,
                      ConstraintProblem.searchCopy.eq.ifFalse.ok.alt2.ifTrue problem network limit order pending agenda
                          store zero narrowed propagated chosen later candidates picked present,
                      foldKeepsFirst narrowed candidates.toList [] Set.empty _ _ (found unbounded value =>
                        match stepped: narrowed.step (Keep chosen (Set.singleton value)) with
                          | (child, Emptied) =>
                            let unchanged := stepEmptied narrowed (Keep chosen (Set.singleton value)) (rewrite stepped)
                            rewrite (rewrite stepped at unchanged)
                          | (child, Narrowed) | (child, Unchanged) =>
                            let wrote := stepRewinds narrowed (Keep chosen (Set.singleton value))
                            let back: child.undoTo narrowed.mark = narrowed :=
                              undoToRewound narrowed child (rewrite stepped at wrote)
                            rewrite searchTrailCopies problem network
                                  (limit.map (enough => enough - found.length))
                                  later
                                  (pending.remove chosen)
                                  (network.wake child Propagation.Agenda.empty chosen)
                                  child
                                  [decreasing := Set.removeSmaller pending chosen present] then
                              match problem.searchCopy network
                                (limit.map (enough => enough - found.length))
                                later
                                (pending.remove chosen)
                                (network.wake child Propagation.Agenda.empty chosen)
                                child with
                                | (more, alsoUnbounded) => rewrite marked, back),
                      restored then
                    pairEta _

--| The search that runs, with its trail, returns exactly what the reference search returns, for
--| every problem, limit and branching order: the solutions found and, when it couldn't finish,
--| the variables left without finite candidates. P4 of
--| docs/reviews/SW-6614-array-solver-statements.md; the search theorems proved of
--| `searchFromCopy` carry over by it.
theorem ConstraintProblem.searchFromIsCopy ∀ [auto ordV: Ord v] [auto ordD: Ord d] (problem: ConstraintProblem v d)
    (limit: Option Nat) (order: Branching v):
    problem.searchFrom limit (branchOn := order) = problem.searchFromCopy limit (branchOn := order) :=
  rewrite searchTrailCopies problem
        (problem.network problem.store.index)
        limit
        order
        problem.variables.toSet
        (problem.network problem.store.index).everything
        problem.store then
    match problem.searchCopy
      (problem.network problem.store.index)
      limit
      order
      problem.variables.toSet
      (problem.network problem.store.index).everything
      problem.store with
      | (found, unbounded) => byComputing
