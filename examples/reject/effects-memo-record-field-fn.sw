-- expect-error: E-ABILITY
-- A `let` bound to a record with an effectful function field, called as
-- `r.go b` after many inert lets, in a function that can't perform: the
-- record type is inert by its type, but `r.go` reads `r` as a receiver
-- (outside `head()`), and before the binding `r.go` found no field, so
-- the effects pre-pass must not reuse what it found for the rest
-- (docs/proposals/effects-memo-across-lets.md).
import Std (Fail, Nat)

def next (k: Nat): {Fail} Nat := match k with
  | Zero => Fail.fail "zero"
  | Succ m => m

type Runner = { go: Nat -> {Fail} Nat }

def recordField (b: Nat): Nat :=
  let a0 := b + 1
  let a1 := b + 2
  let a2 := b + 3
  let a3 := b + 4
  let a4 := b + 5
  let a5 := b + 6
  let a6 := b + 7
  let a7 := b + 8
  let a8 := b + 9
  let a9 := b + 10
  let r: Runner := { go = next }
  let c0 := a0 + a9
  let c1 := a1 + a8
  r.go b
