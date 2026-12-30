-- expect-error: E-INDEX-STUCK
-- Two pairs that differ are no conflict under `Quot.mk`: they may be related,
-- as `(1, 2)` and `(1, 3)` are here, so the match isn't empty. Pairs with
-- `secondHalf` in accept/quot-of-pairs.sw.
def SameFst (p q: (Nat, Nat)): Prop := p.fst = q.fst

def Q: Type := Quot (Nat, Nat) SameFst

type At: Q → Type = | One: At (Quot.mk (1, 2))

def related: At (Quot.mk (1, 3)) → Void
  | ()

def rebuilt (p: (Nat, Nat)): At (Quot.mk (p.fst, p.snd)) → Void
  | ()

def one: At (Quot.mk (1, 3)) :=
  J (q same => At q) One (Quot.sound byComputing: (Quot.mk (1, 2): Q) = Quot.mk (1, 3))

def boom: Void := related one
