-- `let p := e else x` is elaborated as the `match` it stands for, with the
-- pattern's arm first, so the two spellings are one term: each pair below
-- has one hash in this file's hash snapshot (hash_stability).
import Std (Exists, Fail, List, Nat, Option)

def optionLetElse (o: Option Nat): {Fail} Nat :=
  let Some x := o else Fail.fail "none"
  x + 1

def optionMatch (o: Option Nat): {Fail} Nat := match o with
  | Some x => x + 1
  | _ => Fail.fail "none"

def listLetElse (xs: List Nat): Nat :=
  let [x, ..rest] := xs else 0
  x + rest.length

def listMatch (xs: List Nat): Nat := match xs with
  | [x, ..rest] => x + rest.length
  | _ => 0

def typedLetElse (n: Nat): Nat :=
  let Succ m: Nat := n else 7
  m

def typedMatch (n: Nat): Nat := match (n: Nat) with
  | Succ m => m
  | _ => 7

theorem proofLetElse ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) :=
  let Some x := o else Inl byComputing
  Inr (Witness x byComputing)

theorem proofMatch ∀ (o: Option Nat): o = None ∨ (∃ (x: Nat) => o = Some x) := match o with
  | Some x => Inr (Witness x byComputing)
  | _ => Inl byComputing
