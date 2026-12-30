-- A quotient of pairs that relates those with the same first half: the
-- accepted programs nearest to those in soundness/quot-of-pairs.sw and
-- soundness/quot-of-pairs-index.sw.
def SameFst (p q: (Nat, Nat)): Prop := p.fst = q.fst

def Q: Type := Quot (Nat, Nat) SameFst

type R = { q: Q, n: Nat }

theorem rebuilt ∀ (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.fst, p.snd) := byComputing

theorem rebuiltRecord ∀ (r: R): { q = r.q, n = r.n } = r := byComputing

theorem related ∀ (p q: (Nat, Nat)) (h: p.fst = q.fst): (Quot.mk p: Q) = Quot.mk q := Quot.sound h

type At: Q → Type = | One: At (Quot.mk (1, 2))

-- A quotient index that is a variable is solved.
def secondHalf (q: Q) (a: At q): Nat := match a with | One => 2
