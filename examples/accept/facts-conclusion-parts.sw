-- SW-4524: a fact or a listed term that concludes an `∧` or a record of
-- proofs is applied for one part of it, or for the whole.
import Std (Nat, Exists)

theorem side ∀ (p q r: Nat → Prop) (n: Nat) (mk: r n → p n ∧ q n) (have: r n): q n := byFacts

theorem both ∀ (p q r: Nat → Prop) (n: Nat) (mk: r n → p n ∧ q n) (have: r n): p n ∧ q n := byFacts

type Reached (n: Nat): Prop = | Start | Next (before: Reached n)

theorem reached ∀ (n: Nat): Reached n ∧ Reached (n * n) := Both Start Start

theorem listed ∀ (n: Nat): Reached (n * n) := byFacts [reached]

type Within (n: Nat): Prop = { low: 2 ≤ n, high: n ≤ 9 }

theorem field ∀ (r: Nat → Prop) (n: Nat) (mk: r n → Within n) (have: r n): 2 ≤ n := byFacts

theorem record ∀ (r: Nat → Prop) (n: Nat) (mk: r n → Within n) (have: r n): Within n := byFacts

-- Inside it, past the `∀`s and `→`s of a part.
def Reaches (r: Nat → Nat → Prop) (n: Nat): Prop := (∀ (k: Nat) => r n k) ∧ (∃ (k: Nat) => r k n)

theorem under ∀ (r: Nat → Nat → Prop) (ok: Nat → Prop)
    (law: ∀ (k: Nat) => ok k → Reaches r k)
    (n: Nat) (have: ok n) (j: Nat):
    r n j :=
  byFacts

theorem defined ∀ (r: Nat → Nat → Prop) (ok: Nat → Prop)
    (law: ∀ (k: Nat) => ok k → Reaches r k)
    (n: Nat) (have: ok n):
    Reaches r n :=
  byFacts

theorem oneWay ∀ (p q: Nat → Prop) (law: ∀ (k: Nat) => p k ↔ q k) (n: Nat) (have: q n): p n := byFacts

-- `k` is known only from both parts together.
def Joined (p: Nat → Prop) (q: Nat → Nat → Prop) (n k: Nat): Prop := p n ∧ q n k

theorem wholeTellsMore ∀ (p: Nat → Prop) (q ok: Nat → Nat → Prop) (known: Prop) (gives: known → ok 1 2)
    (law: ∀ (n k: Nat) => ok n k → Joined p q n k) (have: known):
    Joined p q 1 2 :=
  byFacts
