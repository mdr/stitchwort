-- expect-error: E-AUTO-STUCK
-- A spec gives a `let` its fact only when it is about the call: `lastOfSpec`
-- is stated about `firstOf`, not `lastOf`, so the line after `let last :=
-- lastOf xs` has no fact about `last` (docs/proposals/effectful-let-facts.md).
import Std (Fail, List, Option, Effect)

def lastOf (xs: List Nat): {Fail} Nat := xs.last.orFail "empty"

def firstOf (xs: List Nat): {Fail} Nat := xs.head.orFail "empty"

theorem lastOfSpec ∀ (xs: List Nat): Effect.Always (x => xs.head = Some x) (firstOf xs) :=
  Option.orFailSpec xs.head "empty"

def headOf (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first

def wrong (xs: List Nat): {Fail} Nat :=
  let last := lastOf xs
  headOf xs last
