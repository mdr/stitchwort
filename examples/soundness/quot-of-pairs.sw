-- expect-error: E-REFL
-- A quotient of pairs that relates those with the same first half. Eta makes
-- a pair equal to the pair of its halves under `Quot.mk`, and no more: not to
-- another pair, related or not, and two quotients aren't equal because a
-- record holds them. Pairs with `rebuilt` and `rebuiltRecord` in
-- accept/quot-of-pairs.sw, and with `related` there, by `Quot.sound`.
def SameFst (p q: (Nat, Nat)): Prop := p.fst = q.fst

def Q: Type := Quot (Nat, Nat) SameFst

type R = { q: Q, n: Nat }

theorem swapped (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.snd, p.fst) := byComputing

theorem otherSecond (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.fst, 0) := byComputing

theorem related (p q: (Nat, Nat)) (h: p.fst = q.fst): (Quot.mk p: Q) = Quot.mk q := byComputing

theorem relatedNumbers: (Quot.mk (1, 2): Q) = Quot.mk (1, 3) := byComputing

theorem anyTwo (x y: Q): x = y := byComputing

theorem inRecord (r s: R) (h: r.n = s.n): r = s := byComputing

theorem otherInRecord (r: R) (x: Q): { q = x, n = r.n } = r := byComputing
