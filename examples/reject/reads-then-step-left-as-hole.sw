-- expect-error: E-UNSOLVED
-- A chain's step written `_` is a proof that nothing works out from the
-- goal: the error is at the `_`, says it is a proof to write, and names
-- the parameter it is for, `Parse.readsThen`'s `readsFirst`. Not "can't
-- work out an implicit argument" with no word of which (SW-7214).
import Std (Char, Nat, Parse)

def two(): {Parse Char} Nat :=
  let a := Parse.nat()
  let b := Parse.nat()
  a + b

theorem firstLeft: Parse.Reads two (taken v => True) :=
  Parse.readsThen _ (r x h => Parse.readsThen Parse.readsNat (r2 y h2 => Parse.readsDone (x + y) byComputing))
