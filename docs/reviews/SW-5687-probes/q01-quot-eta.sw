import Std (Nat)
def SameFst (p q: (Nat, Nat)): Prop := p.fst = q.fst
def Q: Type := Quot (Nat, Nat) SameFst
type R = | MkR (q: Q) (n: Nat)

theorem ok1 ∀ (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.fst, p.snd) := byComputing
theorem bad1 ∀ (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.snd, p.fst) := byComputing
theorem bad2 ∀ (p: (Nat, Nat)): (Quot.mk p: Q) = Quot.mk (p.fst, 0) := byComputing
theorem bad3 ∀ (p q: (Nat, Nat)) (h: p.fst = q.fst): (Quot.mk p: Q) = Quot.mk q := byComputing
theorem bad4 ∀ (x y: Q): x = y := byComputing
theorem bad5 ∀ (r s: R) (h: r.n = s.n): r = s := byComputing
theorem ok2 ∀ (r: R): MkR r.q r.n = r := byComputing
theorem bad6 ∀ (r: R) (x: Q): MkR x r.n = r := byComputing
theorem bad7: (Quot.mk (1, 2): Q) = Quot.mk (1, 3) := byComputing
type AtQ: Q → Type = | AtOne: AtQ (Quot.mk (1, 2))
def bad8: AtQ (Quot.mk (1, 3)) → Void
  | ()
def bad9 (p: (Nat, Nat)): AtQ (Quot.mk (p.fst, p.snd)) → Void
  | ()
