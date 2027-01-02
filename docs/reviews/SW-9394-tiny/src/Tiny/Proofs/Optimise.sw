namespace Tiny.Proofs
import Std (Bool, Int, Result)
import Tiny (..)
import Tiny.Spec (..)

theorem sidesSame ∀ (op: Op) (l r newL newR: Expr) (vars: Vars)
    (sameL: newL.eval vars = l.eval vars)
    (sameR: newR.eval vars = r.eval vars):
    (Bin op newL newR).eval vars = (Bin op l r).eval vars :=
  rewrite sameL then
    match l.eval vars with
      | Ok a => rewrite sameR
      | Err e => byComputing

theorem andSame ∀ (l r newL newR: Expr) (vars: Vars)
    (sameL: newL.eval vars = l.eval vars)
    (sameR: newR.eval vars = r.eval vars):
    (AndAlso newL newR).eval vars = (AndAlso l r).eval vars :=
  rewrite sameL then
    match l.eval vars with
      | Ok (Truth True) => sameR
      | _ => byComputing

theorem orSame ∀ (l r newL newR: Expr) (vars: Vars)
    (sameL: newL.eval vars = l.eval vars)
    (sameR: newR.eval vars = r.eval vars):
    (OrElse newL newR).eval vars = (OrElse l r).eval vars :=
  rewrite sameL then
    match l.eval vars with
      | Ok (Truth False) => sameR
      | _ => byComputing

--| An operator that gives back the number on its left, for this right side.
theorem rightUnit ∀ (op: Op) (e: Expr) (unit: Int) (vars: Vars)
    (number: Sound (e.eval vars) Numbers)
    (gives: ∀ (n: Int) => op.onNumbers n unit = Ok (Number n)):
    e.eval vars = (Bin op e (Lit (Number unit))).eval vars :=
  match e.eval vars with
    | Ok (Number n) => (gives n).flipped
    | Err error => byComputing

theorem leftUnit ∀ (op: Op) (e: Expr) (unit: Int) (vars: Vars)
    (number: Sound (e.eval vars) Numbers)
    (gives: ∀ (n: Int) => op.onNumbers unit n = Ok (Number n)):
    e.eval vars = (Bin op (Lit (Number unit)) e).eval vars :=
  match e.eval vars with
    | Ok (Number n) => (gives n).flipped
    | Err error => byComputing

theorem simplifyKeeps ∀ (op: Op) (left right: Expr) (vars: Vars)
    (numberL: Sound (left.eval vars) Numbers)
    (numberR: Sound (right.eval vars) Numbers):
    (simplify op left right).eval vars = (Bin op left right).eval vars :=
  match op, left, right with
    | op, Lit a, Lit b => cases
    | Plus, e, Lit (Number 0) => rightUnit Plus e 0 vars numberL (n => rewrite (arithmetic: n + 0 = n))
    | Plus, Lit (Number 0), e => leftUnit Plus e 0 vars numberR (n => rewrite (arithmetic: 0 + n = n))
    | Minus, e, Lit (Number 0) => rightUnit Minus e 0 vars numberL (n => rewrite (arithmetic: n - 0 = n))
    | Times, e, Lit (Number 1) => rightUnit Times e 1 vars numberL (n => rewrite (arithmetic: n * 1 = n))
    | Times, Lit (Number 1), e => leftUnit Times e 1 vars numberR (n => rewrite (arithmetic: 1 * n = n))
    | Over, e, Lit (Number 1) => rightUnit Over e 1 vars numberL (n => rewrite (arithmetic: n / 1 = n))
    | op, l, r => byComputing

theorem optimiseKeeps ∀ (expr: Expr) (kinds: Kinds) (vars: Vars) (kind: Kind)
    (accepted: expr.kind kinds = Ok kind)
    (fits: Fits vars kinds):
    expr.optimise.eval vars = expr.eval vars :=
  match expr with
    | Lit _ | Var _ => byComputing
    | Bin op l r =>
      match hl: expect Numbers l (l.kind kinds) with
        | Ok kl =>
          match hr: expect Numbers r (r.kind kinds) with
            | Ok kr =>
              let (foundL, _) := expectFound Numbers l _ kl hl
              let (foundR, _) := expectFound Numbers r _ kr hr
              let sameL := optimiseKeeps l kinds vars Numbers foundL fits
              let sameR := optimiseKeeps r kinds vars Numbers foundR fits
              let soundL: Sound (l.optimise.eval vars) Numbers :=
                rewrite sameL then exprSound l kinds vars Numbers foundL fits
              let soundR: Sound (r.optimise.eval vars) Numbers :=
                rewrite sameR then exprSound r kinds vars Numbers foundR fits
              calc (simplify op l.optimise r.optimise).eval vars
                _ = (Bin op l.optimise r.optimise).eval vars :=
                  simplifyKeeps op l.optimise r.optimise vars soundL soundR
                _ = (Bin op l r).eval vars := sidesSame op l r l.optimise r.optimise vars sameL sameR
    | Not inner =>
      let (found, _) := expectFound Truths inner _ kind accepted
      let same := optimiseKeeps inner kinds vars Truths found fits
      match inner.optimise with
        | Lit (Truth b) => rewrite <- same
        | _ => rewrite <- same
    | AndAlso l r =>
      match hl: expect Truths l (l.kind kinds) with
        | Ok kl =>
          let (foundL, _) := expectFound Truths l _ kl hl
          let (foundR, _) := expectFound Truths r _ kind accepted
          let sameL := optimiseKeeps l kinds vars Truths foundL fits
          let sameR := optimiseKeeps r kinds vars Truths foundR fits
          match l.optimise with
            | Lit (Truth True) => rewrite <- sameL then sameR
            | Lit (Truth False) => rewrite <- sameL
            | other => andSame l r other r.optimise vars sameL sameR
    | OrElse l r =>
      match hl: expect Truths l (l.kind kinds) with
        | Ok kl =>
          let (foundL, _) := expectFound Truths l _ kl hl
          let (foundR, _) := expectFound Truths r _ kind accepted
          let sameL := optimiseKeeps l kinds vars Truths foundL fits
          let sameR := optimiseKeeps r kinds vars Truths foundR fits
          match l.optimise with
            | Lit (Truth True) => rewrite <- sameL
            | Lit (Truth False) => rewrite <- sameL then sameR
            | other => orSame l r other r.optimise vars sameL sameR

theorem optimiserKeepsMeaning: OptimiserKeepsMeaning := optimiseKeeps
