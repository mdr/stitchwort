-- Facts about `Text` that a program's proofs need, each tried with `auto`.
-- `stitchwort check text-lemmas.sw` says which are not there.
namespace Probe

import Std (auto, List, Nat, Text)

theorem emptyRight ∀ (t: Text): t ++ "" = t := auto
theorem emptyLeft ∀ (t: Text): "" ++ t = t := auto
theorem assoc ∀ (a b c: Text): a ++ b ++ c = a ++ (b ++ c) := auto
theorem concatCons ∀ (t: Text) (ts: List Text): Text.concat [t, ..ts] = t ++ Text.concat ts := auto
theorem natToText ∀ (m n: Nat) (same: m.toText = n.toText): m = n := auto
theorem sameChars ∀ (a b: Text) (same: a.toList = b.toList): a = b := auto
