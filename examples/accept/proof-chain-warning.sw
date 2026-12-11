-- expect-warning: L-PROOF-CHAIN
-- An equality chained by nesting `trans` two deep warns (L-PROOF-CHAIN,
-- D3656), however it is laid out: the intermediate terms are nowhere in the
-- source. `examples/accept/proof-chain-calc.sw` is the same proof as a `calc`.
-- Each form is reported once, at the outermost call: the function form, the
-- method form, and a method whose receiver is itself a `trans`. A single
-- `trans` doesn't warn. A nest of `Iff.trans` warns too, suggesting `_ ↔ q` lines.
import Std (Eq, Iff)

theorem nested ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := Eq.trans ab (Eq.trans bc cd)

theorem method ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := ab.trans (bc.trans cd)

theorem receiver ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := (ab.trans bc).trans cd

theorem oneLine ∀ (a b c d: Nat) (ab: a = b) (bc: b = c) (cd: c = d): a = d := Eq.trans ab (Eq.trans bc cd)

theorem single ∀ (a b c: Nat) (ab: a = b) (bc: b = c): a = c := Eq.trans ab bc

theorem iffNested ∀ (p q r s: Prop) (pq: p ↔ q) (qr: q ↔ r) (rs: r ↔ s): p ↔ s := Iff.trans pq (Iff.trans qr rs)
