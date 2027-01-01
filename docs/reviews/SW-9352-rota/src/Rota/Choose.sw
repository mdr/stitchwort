-- Searching: an ability for making choices, and what can be done with it.
namespace Rota.Choose
import Std (Empty, List, Nat, Option)

-- `pick` takes one of some options; `giveUp` says that the choices so far lead
-- nowhere, and why.
ability Choose (option why: Type) where
  pick: List option → {Choose option why} option
  giveUp: why → {Choose option why} Empty

type Status =
  | Looking -- every way so far has been tried
  | Satisfied -- stopped early, having what was wanted
  | Tired -- stopped early, after too many dead ends

-- How far a search has come: what it has `kept` of the answers, how many more
-- dead ends it will put up with, and the dead end that came furthest.
type Search (kept why: Type) = {
  kept: kept,
  patience: Nat,
  furthest: Option why,
  status: Status
}

type Next (kept: Type) = | Enough (kept: kept) | More (kept: kept)

-- Tries the options of each `pick` in order, first to last, and shows every
-- answer to `keep`, which says what to keep and whether to go on.
def search (keep: kept → answer → Next kept) (further: why → why → Bool)
    (start: Search kept why) (prog: () → {Choose option why} answer):
    Search kept why :=
  let run: Search kept why → Search kept why :=
    handle prog() with
      | return answer => state =>
        match keep state.kept answer with
          | Enough kept => { state | kept, status = Satisfied }
          | More kept => { state | kept }
      | pick options, resume => state =>
        options.foldLeft state (state option => if state.status == Looking then resume option state else state)
      | giveUp why, _ => state => state.deadEnd further why
  run start

def Search.deadEnd (state: Search kept why) (further: why → why → Bool) (reason: why): Search kept why :=
  let furthest := match state.furthest with
    | Some best if !(further reason best) => best
    | _ => reason
  match state.patience with
    | 0 => { state | furthest = Some furthest, status = Tired }
    | Succ patience => { state | furthest = Some furthest, patience }

def Search.from (start: kept) (patience: Nat): Search kept why :=
  { kept = start, patience, furthest = None, status = Looking }

-- The first answer.
def first (further: why → why → Bool) (patience: Nat) (prog: () → {Choose option why} answer):
    Search (Option answer) why :=
  search (_ answer => Enough (Some answer)) further (Search.from None patience) prog

-- The answers, up to `limit` of them, the last one first.
def upTo (limit: Nat) (further: why → why → Bool) (patience: Nat) (prog: () → {Choose option why} answer):
    Search (List answer) why :=
  search (keepUpTo limit) further (Search.from [] patience) prog

def keepUpTo (limit: Nat) (kept: List answer) (found: answer): Next (List answer) :=
  let kept := [found, ..kept]
  if kept.length < limit then More kept else Enough kept

-- The answer with the lowest score among the first `limit`, and how many there were.
def best (score: answer → Nat) (limit: Nat) (further: why → why → Bool)
    (patience: Nat) (prog: () → {Choose option why} answer):
    Search (Best answer) why :=
  search (keepBest score limit) further (Search.from { seen = 0, answer = None } patience) prog

type Best (answer: Type) = { seen: Nat, answer: Option answer }

def keepBest (score: answer → Nat) (limit: Nat) (kept: Best answer) (found: answer): Next (Best answer) :=
  let better := match kept.answer with
    | Some best if score best <= score found => best
    | _ => found
  let kept: Best answer := { seen = kept.seen + 1, answer = Some better }
  if kept.seen < limit then More kept else Enough kept
