-- expect-error: E-TYPE-MISMATCH
-- A chain's first lemma about a `text` read where the goal's parser starts
-- with `Parse.nat ()`: the headline names the two parsers (SW-7408).
import Std (Char, Nat, Parse)

def two(): {Parse Char} Nat :=
  let a := Parse.nat()
  let b := Parse.nat()
  a + b

theorem wrongFirstText: Parse.Reads two (taken v => True) := Parse.readsThen (Parse.readsText "ab") (r x h =>
  Parse.readsThen Parse.readsNat (r2 y h2 => Parse.readsDone (x + y) byComputing))
