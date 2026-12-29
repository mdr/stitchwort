-- A local definition that uses a `let` whose value is a `match` on something
-- that holds a proof (the bound `auto` finds for `xs.getLt 0`), where a later
-- `match` needs the definition finished: with the `match` on a `let` of it,
-- with an equation for it or not, and on it as written (SW-8961).
import Std (Nat, List, Option)

def onLet (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else xs.length
  let a := match m with
    | 0 => 7
    | Succ j => j
  def weight (x: Nat): Nat := x + a
  match xs.minBy weight with
    | None => 0
    | Some c => c

def onLetUsesM (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else xs.length
  let a := match m with
    | 0 => 7
    | Succ j => j
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => a
    | Some c => c

def named (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else xs.length
  let a := match h: m with
    | 0 => 7
    | Succ j => j
  def weight (x: Nat): Nat := x + a
  match xs.minBy weight with
    | None => 0
    | Some c => c

def namedUsesM (xs: List Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else xs.length
  let a := match h: m with
    | 0 => 7
    | Succ j => j
  def weight (x: Nat): Nat := x + m
  match xs.minBy weight with
    | None => a
    | Some c => c

def direct (xs: List Nat): Nat :=
  let a := match (if 1 < xs.length then xs.getLt 0 else xs.length) with
    | 0 => 7
    | Succ j => j
  def weight (x: Nat): Nat := x + a
  match xs.minBy weight with
    | None => 0
    | Some c => c

theorem onLetRuns: onLet [3, 4] = 3 := byComputing
theorem onLetUsesMRuns: onLetUsesM [3, 4] = 3 := byComputing
theorem namedRuns: named [3, 4] = 3 := byComputing
theorem namedUsesMRuns: namedUsesM [3, 4] = 3 := byComputing
theorem directRuns: direct [3, 4] = 3 := byComputing
