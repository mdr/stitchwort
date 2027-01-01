-- `unfold step` is the `step` in scope, not every function whose name ends
-- so: `Left.step` keeps its lemma. A local function, which no name in scope
-- means, is still unfolded by the end of its name (SW-9348).
import Std (Nat, Option, Parse)

def look(): {Parse Nat} Option Nat := Parse.next (n => True)

@[walk]
theorem givesLook: Parse.Gives Parse.Invariant.any (() => look()) ((v: Option Nat) => True) :=
  Parse.readsWeaken (Parse.readsNext (n => True)) (read value proved => byComputing)

def Left.step (fuel: Nat): {Parse Nat} Nat := match fuel with
  | Zero => 0
  | Succ more =>
    match look() with
      | Some n => Left.step more
      | None => 0

@[walk]
theorem givesLeft ∀ (fuel: Nat): Parse.Gives Parse.Invariant.any (() => Left.step fuel) (n => n = 0) := byWalking []

def step(): {Parse Nat} Option Nat := look()

def both (fuel: Nat): {Parse Nat} Nat :=
  let first := step()
  Left.step fuel

theorem givesBoth ∀ (fuel: Nat): Parse.Gives Parse.Invariant.any (() => both fuel) (n => n = 0) :=
  byWalking [unfold step]

def outer(): {Parse Nat} Nat :=
  def inner(): {Parse Nat} Nat :=
    let found := look()
    0
  inner()

theorem givesOuter: Parse.Gives Parse.Invariant.any (() => outer()) (n => n = 0) := byWalking [unfold inner]
