namespace Tiny.Proofs
import Std (Bool, Result)
import Tiny (..)
import Tiny.Spec (..)

theorem expectFound ∀ (wanted: Kind) (at: Expr) (found: Result Kind TypeError) (kind: Kind)
    (h: expect wanted at found = Ok kind):
    found = Ok wanted ∧ kind = wanted :=
  cases

theorem applySound ∀ (op: Op) (a b: Value)
    (ka: a.kind = Numbers)
    (kb: b.kind = Numbers):
    Sound (op.apply a b) op.result :=
  cases

theorem exprSound ∀ (expr: Expr) (kinds: Kinds) (vars: Vars) (kind: Kind)
    (accepted: expr.kind kinds = Ok kind)
    (fits: Fits vars kinds):
    Sound (expr.eval vars) kind :=
  match expr with
    | Lit v => cases
    | Var name =>
      match slot: kinds.get name with
        | Some { kind = k, sure = True } =>
          let (value, found, same) := fits name k slot
          rewrite found then cases
    | Bin op l r =>
      match hl: expect Numbers l (l.kind kinds) with
        | Ok kl =>
          match hr: expect Numbers r (r.kind kinds) with
            | Ok kr =>
              let (foundL, _) := expectFound Numbers l _ kl hl
              let (foundR, _) := expectFound Numbers r _ kr hr
              let soundL := exprSound l kinds vars Numbers foundL fits
              let soundR := exprSound r kinds vars Numbers foundR fits
              match el: l.eval vars with
                | Err e => cases
                | Ok a =>
                  match er: r.eval vars with
                    | Err e => cases
                    | Ok b =>
                      let sound := applySound op a b soundL soundR
                      cases
    | Not inner =>
      let (found, same) := expectFound Truths inner _ kind accepted
      let sound := exprSound inner kinds vars Truths found fits
      cases
    | AndAlso l r | OrElse l r =>
      match hl: expect Truths l (l.kind kinds) with
        | Ok kl =>
          let (foundL, _) := expectFound Truths l _ kl hl
          let (foundR, same) := expectFound Truths r _ kind accepted
          let soundL := exprSound l kinds vars Truths foundL fits
          let soundR := exprSound r kinds vars Truths foundR fits
          cases

theorem checkedNeverGoesWrong: CheckedNeverGoesWrong := exprSound
