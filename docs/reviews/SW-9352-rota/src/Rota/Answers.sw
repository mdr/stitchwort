-- What a search is a search of: all the answers that choosing can lead to, in
-- order. A search goes through them from the front.
namespace Rota.Answers
import Rota.Choose (..)
import Rota.Choose.Choose (giveUp, pick)
import Std (Effect, Eq, List)
import Std.Effect.AlwaysTreeOf (AlwaysCall)

-- Every answer, trying the options of each `pick` in order.
def answers (prog: () → {Choose option why} answer): List answer :=
  handle prog() with
    | return answer => [answer]
    | pick options, resume => options.flatMap resume
    | giveUp _, _ => []

theorem answersPick ∀ (options: List option) (rest: option → {Choose option why} a):
    answers (() => rest (pick options)) = options.flatMap (option => answers (() => rest option)) :=
  List.flatMapCong _ _ _ (option => rewrite Effect.translateNoOp _)

theorem searchPick ∀ (keep: kept → answer → Next kept) (further: why → why → Bool) (start: Search kept why)
    (options: List option) (rest: option → {Choose option why} answer):
    search keep further start (() => rest (pick options))
      = options.foldLeft start (state option =>
        if state.status == Looking then search keep further state (() => rest option) else state) :=
  List.foldLeftCong _ _ _ _ (state option => rewrite Effect.translateNoOp _)

theorem answersThen ∀ (t: () → {Choose option why} a) (k: a → {Choose option why} b)
    (tree: Effect.AlwaysTree (_ => Unit) (t ())):
    answers (() => k (t ())) = (answers t).flatMap (x => answers (() => k x)) :=
  match reify t with
    | return x => Eq.flipped (List.appendNil (answers (() => k x)))
    | Choose.pick options, rest =>
      match tree with
        | AlwaysCall later =>
          calc answers (() => k (rest (pick options)))
            _ = options.flatMap (y => answers (() => k (rest y))) := answersPick options (k ∘ rest)
            _ = options.flatMap (y => (answers (() => rest y)).flatMap (x => answers (() => k x))) :=
              List.flatMapCong _ _ _ (y => answersThen (() => rest y) k (later y))
            _ = (options.flatMap (y => answers (() => rest y))).flatMap (x => answers (() => k x)) :=
              Eq.flipped (List.flatMapAssoc _ _ _)
            _ = (answers (() => rest (pick options))).flatMap (x => answers (() => k x)) :=
              rewrite answersPick options rest
    | Choose.giveUp why, rest => byComputing

-- Keeping each of the answers in turn.
def keepAll (keep: kept → answer → Next kept) (start: kept) (found: List answer): kept :=
  found.foldLeft start (kept answer => (keep kept answer).kept)

-- From `start`, the search tried some of the answers from the front, and only
-- leaves any untried when its status says so.
type Trace (kept answer why: Type) (keep: kept → answer → Next kept)
    (all: List answer) (start end: Search kept why): Prop = {
  tried: List answer,
  rest: List answer,
  all: all = tried ++ rest,
  kept: end.kept = keepAll keep start.kept tried,
  looking: end.status = Looking → rest = [],
  satisfied: end.status = Satisfied → start.status = Satisfied ∨ tried ≠ []
}

-- What is done with each option once the search has stopped: nothing.
theorem stays ∀ (next: option → Search kept why → Search kept why) (options: List option) (state: Search kept why)
    (stopped: state.status ≠ Looking):
    options.foldLeft state (state option => if state.status == Looking then next option state else state) = state :=
  match options with
    | [] => byComputing
    | [_, ..rest] =>
      let no: (state.status == Looking) = False := stopped
      rewrite no then stays next rest state stopped

theorem noneAfter ∀ (xs ys: List a) (none: xs ++ ys = []): ys = [] := match xs with | [] => none

theorem traceOptions ∀ (keep: kept → answer → Next kept)
    (next: option → Search kept why → Search kept why) (found: option → List answer)
    (each: ∀ (option: option) (state: Search kept why) => state.status = Looking
      → Trace kept answer why keep (found option) state (next option state))
    (options: List option) (start: Search kept why)
    (looking: start.status = Looking):
    Trace kept answer why keep
      (options.flatMap found)
      start
      (options.foldLeft start (state option => if state.status == Looking then next option state else state)) :=
  match options with
    | [] => {
      tried = [],
      rest = [],
      all = byComputing,
      kept = byComputing,
      looking = _ => byComputing,
      satisfied = yes => Inl yes
    }
    | [option, ..others] =>
      let yes: (start.status == Looking) = True := looking
      let first := each option start looking
      rewrite yes then
        if on: (next option start).status = Looking then
          let second := traceOptions keep next found each others (next option start) on
          match first, second with
            | { tried = some, rest = left, all = one, kept = kept1, looking = done, .. }, {
                tried = more,
                rest,
                all = two,
                kept = kept2,
                looking,
                satisfied
              } =>
              let whole: found option = some := rewrite one, done on then List.appendNil _
              {
                tried = some ++ more,
                rest,
                all = (rewrite whole, two then Eq.flipped (List.appendAssoc _ _ _)),
                kept = (rewrite kept2, kept1 then Eq.flipped (List.foldLeftAppend _ _ _ _)),
                looking,
                satisfied = ended =>
                  match satisfied ended with
                    | Inl early => (rewrite on at early then cases)
                    | Inr found => Inr (none => found (noneAfter _ _ none))
              }
        else
          rewrite stays next others (next option start) on then
            match first with
              | { tried, rest, all, kept, satisfied, .. } => {
                tried,
                rest = rest ++ others.flatMap found,
                all = (rewrite all then List.appendAssoc _ _ _),
                kept,
                looking = still => (on still).impossible,
                satisfied
              }

theorem searchTrace ∀ (keep: kept → answer → Next kept)
    (further: why → why → Bool) (prog: () → {Choose option why} answer)
    (tree: Effect.AlwaysTree (_ => Unit) (prog ())) (start: Search kept why)
    (looking: start.status = Looking):
    Trace kept answer why keep (answers prog) start (search keep further start prog) :=
  match reify prog with
    | return x =>
      match kept: keep start.kept x with
        | Enough _ => {
          tried = [x],
          rest = [],
          all = byComputing,
          kept = (rewrite kept),
          looking = still => byComputing,
          satisfied = ended => Inr cases
        }
        | More _ => {
          tried = [x],
          rest = [],
          all = byComputing,
          kept = (rewrite kept),
          looking = still => byComputing,
          satisfied = ended => Inr cases
        }
    | Choose.pick options, rest =>
      match tree with
        | AlwaysCall later =>
          let trace :=
            traceOptions keep
              (option state => search keep further state (() => rest option))
              (option => answers (() => rest option))
              (option state on => searchTrace keep further (() => rest option) (later option) state on)
              options
              start
              looking
          rewrite <- answersPick options rest, <- searchPick keep further start options rest at trace then trace
    | Choose.giveUp why, rest =>
      match start.patience with
        | 0 => {
          tried = [],
          rest = [],
          all = byComputing,
          kept = byComputing,
          looking = _ => byComputing,
          satisfied = cases
        }
        | Succ _ => {
          tried = [],
          rest = [],
          all = byComputing,
          kept = byComputing,
          looking = _ => byComputing,
          satisfied = yes => Inl yes
        }

theorem answersBind ∀ (t: () → {Choose option why} a) (k: a → {Choose option why} b):
    answers (() => k (t ())) = (answers t).flatMap (x => answers (() => k x)) :=
  answersThen t k (Effect.Always.tree (_ => Unit) (t ()) (Effect.alwaysUnit (t ())))
