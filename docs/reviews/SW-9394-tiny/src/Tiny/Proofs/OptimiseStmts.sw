namespace Tiny.Proofs
import Std (Bool, List, Map, Nat, Result)
import Tiny (..)
import Tiny.Spec (..)

theorem runAppend ∀ (first second: List Stmt) (turns: Nat) (state: State):
    Stmt.runAll (first ++ second) turns state
      = (match Stmt.runAll first turns state with
        | Stopped error printed => Stopped error printed
        | Finished next => Stmt.runAll second turns next) :=
  match first with
    | [] => byComputing
    | [one, ..more] =>
      match one.run turns state with
        | Stopped _ _ => byComputing
        | Finished next => runAppend more second turns next

theorem runOne ∀ (stmt: Stmt) (turns: Nat) (state: State): Stmt.runAll [stmt] turns state = stmt.run turns state :=
  match stmt.run turns state with
    | Stopped _ _ => byComputing
    | Finished _ => byComputing

theorem ifSame ∀ (new old: Expr) (newYes newNo yes no: List Stmt) (turns: Nat) (state: State)
    (same: new.eval state.vars = old.eval state.vars)
    (sameYes: Stmt.runAll newYes turns state = Stmt.runAll yes turns state)
    (sameNo: Stmt.runAll newNo turns state = Stmt.runAll no turns state):
    (If new newYes newNo).run turns state = (If old yes no).run turns state :=
  rewrite same then
    match old.eval state.vars with
      | Ok (Truth True) => sameYes
      | Ok (Truth False) => sameNo
      | Ok (Number _) | Err _ => byComputing

theorem whileSame ∀ (new old: Expr) (newBody body: List Stmt) (kinds afterBody: Kinds)
    (same: ∀ (vars: Vars) => Fits vars kinds → new.eval vars = old.eval vars)
    (sameBody: ∀ (turns: Nat) (state: State) => Fits state.vars kinds
      → Stmt.runAll newBody turns state = Stmt.runAll body turns state)
    (accepted: Stmt.checkAll body kinds = Ok afterBody)
    (turns: Nat) (state: State)
    (fits: Fits state.vars kinds):
    (While new newBody).run turns state = (While old body).run turns state :=
  rewrite same state.vars fits then
    match old.eval state.vars with
      | Ok (Truth False) | Ok (Number _) | Err _ => byComputing
      | Ok (Truth True) =>
        match turns with
          | Zero => byComputing
          | Succ fewer =>
            let fine := stmtsFine body fewer state kinds afterBody accepted fits
            rewrite sameBody fewer state fits then
              match Stmt.runAll body fewer state with
                | Stopped _ _ => byComputing
                | Finished next =>
                  whileSame new old newBody body kinds afterBody same sameBody accepted fewer next
                    (fitsLess next.vars afterBody kinds fine (name kind is =>
                      checkAllKeeps body kinds afterBody name kind accepted is))

theorem stmtSame ∀ (stmt: Stmt) (turns: Nat) (state: State) (kinds after: Kinds)
    (accepted: stmt.check kinds = Ok after)
    (fits: Fits state.vars kinds):
    Stmt.runAll stmt.optimise turns state = stmt.run turns state :=
  match stmt with
    | Assign to value =>
      match hv: value.kind kinds with
        | Ok found =>
          rewrite runOne (Assign to value.optimise) turns state, optimiseKeeps value kinds state.vars found hv fits
    | Print value =>
      match hv: value.kind kinds with
        | Ok found =>
          rewrite runOne (Print value.optimise) turns state, optimiseKeeps value kinds state.vars found hv fits
    | If condition yes no =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hy: Stmt.checkAll yes kinds with
            | Ok afterYes =>
              match hn: Stmt.checkAll no kinds with
                | Ok afterNo =>
                  let (isTruth, _) := expectFound Truths condition _ _ hc
                  let same := optimiseKeeps condition kinds state.vars Truths isTruth fits
                  let sameYes := stmtsSame yes turns state kinds afterYes hy fits
                  let sameNo := stmtsSame no turns state kinds afterNo hn fits
                  match condition.optimise with
                    | Lit (Truth True) => rewrite <- same then sameYes
                    | Lit (Truth False) => rewrite <- same then sameNo
                    | other =>
                      rewrite runOne (If other (Stmt.optimiseAll yes) (Stmt.optimiseAll no)) turns state then
                        ifSame other condition _ _ yes no turns state same sameYes sameNo
    | While condition body =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hb: Stmt.checkAll body kinds with
            | Ok afterBody =>
              let (isTruth, _) := expectFound Truths condition _ _ hc
              let same := optimiseKeeps condition kinds state.vars Truths isTruth fits
              match condition.optimise with
                | Lit (Truth False) => rewrite <- same
                | other =>
                  rewrite runOne (While other (Stmt.optimiseAll body)) turns state then
                    whileSame other condition _ body kinds afterBody
                      (vars fits => optimiseKeeps condition kinds vars Truths isTruth fits)
                      (turns state fits => stmtsSame body turns state kinds afterBody hb fits)
                      hb
                      turns
                      state
                      fits

theorem stmtsSame ∀ (stmts: List Stmt) (turns: Nat) (state: State) (kinds after: Kinds)
    (accepted: Stmt.checkAll stmts kinds = Ok after)
    (fits: Fits state.vars kinds):
    Stmt.runAll (Stmt.optimiseAll stmts) turns state = Stmt.runAll stmts turns state :=
  match stmts with
    | [] => byComputing
    | [first, ..rest] =>
      match h: first.check kinds with
        | Ok next =>
          let fine := stmtFine first turns state kinds next h fits
          rewrite runAppend first.optimise (Stmt.optimiseAll rest) turns state,
              stmtSame first turns state kinds next h fits then
            match first.run turns state with
              | Stopped _ _ => byComputing
              | Finished middle => stmtsSame rest turns middle next after accepted fine

theorem optimiserKeepsPrograms: OptimiserKeepsPrograms := program kinds turns accepted =>
  stmtsSame program turns State.start Map.empty kinds accepted (emptyFits _)
