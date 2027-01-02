-- What `make` promises, whatever it answers.
namespace Rota.Made
import Rota (..)
import Rota.Answers (..)
import Rota.Choose (..)
import Rota.Found (planFinds)
import Rota.Main (..)
import Rota.Plan (..)
import Rota.Planned (planKeeps)
import Rota.Spec (..)
import Std (Effect, List, Nat, Option)

-- `kept` is the best of the answers in `seen`.
def BestOf (score: answer → Nat) (seen: List answer) (kept: Best answer): Prop :=
  kept.seen = seen.length
    ∧ (kept.answer = None → seen = [])
    ∧ (∀ (best: answer) => kept.answer = Some best → best ∈ seen ∧ (∀ (other ∈ seen) => score best ≤ score other))

theorem keptEither ∀ [enough: Bool] [all: kept]: (if enough then More all else Enough all).kept = all := cases enough

theorem bestOfStep ∀ (score: answer → Nat) (limit: Nat) (seen: List answer) (kept: Best answer) (next: answer)
    (so: BestOf score seen kept):
    BestOf score (seen ++ [next]) (keepBest score limit kept next).kept :=
  match so with
    | (count, empty, lowest) =>
      let count: kept.seen + 1 = (seen ++ [next]).length := rewrite List.lengthAppend seen [next], count
      let isIn: next ∈ seen ++ [next] := List.memAppendRight next seen [next] (Inl (byComputing: next = next))
      match was: kept.answer with
        | None =>
          let all: BestOf score (seen ++ [next]) { seen = kept.seen + 1, answer = Some next } := (
            count,
            (none => cases),
            (best is =>
              rewrite <- Option.someInjective is then
                (
                  isIn,
                  other among =>
                    rewrite empty was at among then
                      match among with
                        | Inl same => rewrite same then arithmetic
                        | Inr no => cases
                ))
          )
          rewrite keptEither then all
        | Some old =>
          let (among, low) := lowest old was
          if better: score old ≤ score next then
            let all: BestOf score (seen ++ [next]) { seen = kept.seen + 1, answer = Some old } := (
              count,
              (none => cases),
              (best is =>
                rewrite <- Option.someInjective is then
                  (
                    List.memAppendLeft _ _ _ among,
                    other isThere =>
                      match List.memAppendElim _ _ _ isThere with
                        | Inl before => low other before
                        | Inr (Inl same) => rewrite <- same then better
                        | Inr (Inr no) => cases
                  ))
            )
            rewrite better, keptEither then all
          else
            let all: BestOf score (seen ++ [next]) { seen = kept.seen + 1, answer = Some next } := (
              count,
              (none => cases),
              (best is =>
                rewrite <- Option.someInjective is then
                  (
                    isIn,
                    other isThere =>
                      match List.memAppendElim _ _ _ isThere with
                        | Inl before => arithmetic [low other before]
                        | Inr (Inl same) => rewrite <- same then arithmetic
                        | Inr (Inr no) => cases
                  ))
            )
            let worse: (score old <= score next) = False := better
            rewrite worse, keptEither then all

theorem bestOfAll ∀ (score: answer → Nat) (limit: Nat) (more seen: List answer) (kept: Best answer)
    (so: BestOf score seen kept):
    BestOf score (seen ++ more) (keepAll (keepBest score limit) kept more) :=
  match more with
    | [] => rewrite List.appendNil seen then so
    | [next, ..rest] =>
      let after := bestOfAll score limit rest (seen ++ [next]) _ (bestOfStep score limit seen kept next so)
      rewrite List.appendAssoc seen [next] rest at after then after

-- What `best` has looked at is the front of all the answers, and all of them
-- unless it says that it stopped early.
theorem bestTrace ∀ (score: answer → Nat) (limit: Nat) (further: why → why → Bool)
    (patience: Nat) (prog: () → {Choose option why} answer):
    let result := best score limit further patience prog
    ∃ (tried rest: List answer) => answers prog = tried ++ rest
      ∧ BestOf score tried result.kept
      ∧ (result.status = Looking → rest = [])
      ∧ (result.status = Satisfied → tried ≠ []) :=
  let trace :=
    searchTrace
      (keepBest score limit)
      further
      prog
      (Effect.Always.tree (_ => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
      (Search.from { seen = 0, answer = None } patience)
      byComputing
  match trace with
    | { tried, rest, all, kept, looking, satisfied } =>
      let none: BestOf score [] ({ seen = 0, answer = None }: Best answer) :=
        (byComputing, (_ => byComputing), (best is => cases))
      (
        tried,
        rest,
        all,
        (rewrite kept then bestOfAll score limit tried [] _ none),
        looking,
        (ended =>
          match satisfied ended with
            | Inl early => cases
            | Inr some => some)
      )

-- The rota that `make` answers with is one of the first `of` that the plan
-- comes to, and no other of those costs less.
theorem makeFairest ∀ (problem: Problem) (rota: Rota) (of: Nat)
    (made: problem.make = Fairest rota of):
    ∃ (tried rest: List Rota) => answers (() => problem.plan) = tried ++ rest
      ∧ tried.length = of
      ∧ rota ∈ tried
      ∧ (∀ (other ∈ tried) => problem.cost rota ≤ problem.cost other) :=
  let score := problem.cost
  match bestTrace score compared Stuck.further patience (() => problem.plan) with
    | (tried, rest, all, (count, _, lowest), _, _) =>
      match answer: (best score compared Stuck.further patience (() => problem.plan)).kept.answer with
        | Some found =>
          let chosen: found = rota := cases
          let many: (best score compared Stuck.further patience (() => problem.plan)).kept.seen = of := cases
          let (isIn, low) := lowest found byComputing
          rewrite <- chosen then (tried, rest, all, (rewrite <- count, many), isIn, low)
        | None =>
          match (best score compared Stuck.further patience (() => problem.plan)).status with
            | Tired => cases

-- The rota that `make` answers with keeps every rule.
theorem makeKeeps ∀ (problem: Problem) (once: problem.shifts.Distinct) (rota: Rota) (of: Nat)
    (made: problem.make = Fairest rota of):
    Keeps problem rota :=
  let (tried, rest, all, _, isIn, _) := makeFairest problem rota of made
  planKeeps problem once rota (rewrite all then List.memAppendLeft _ _ _ isIn)

-- When `make` says that there is no rota, there is none.
theorem makeNone ∀ (problem: Problem) (once: problem.shifts.Distinct) (stuck: Option Stuck)
    (made: problem.make = NoRota stuck) (rota: Rota):
    ¬Keeps problem rota :=
  keeps => planFinds problem once rota keeps (noPlans problem stuck made)

-- It says so only when the plan comes to none, whichever way its choices go.
theorem noPlans ∀ (problem: Problem) (stuck: Option Stuck)
    (made: problem.make = NoRota stuck):
    answers (() => problem.plan) = [] :=
  let score := problem.cost
  match bestTrace score compared Stuck.further patience (() => problem.plan) with
    | (tried, rest, all, (_, empty, _), looking, satisfied) =>
      match answer: (best score compared Stuck.further patience (() => problem.plan)).kept.answer with
        | None =>
          let nothing := empty byComputing
          match status: (best score compared Stuck.further patience (() => problem.plan)).status with
            | Looking => rewrite all, nothing, looking byComputing
            | Satisfied => (satisfied byComputing nothing).impossible
