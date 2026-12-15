-- expect-error: E-REWRITE-MOTIVE
-- The goal of the `rewrite` holds `need`'s implicit `t`, unknown until the
-- next line fixes it as the theorem's `t: Tagged (g n)`. With it, replacing
-- `g n` leaves `p x' t`, where `p` wants a `Tagged x'`. The motive can't be
-- checked while `t` is unknown, so it is checked at the end of the
-- declaration, rather than reaching the kernel as a bare type mismatch
-- inside the `J`.

type Tagged: Nat → Type = | Tag (n: Nat): Tagged n

type Pin: (m: Nat) → Tagged m → Type = | MkPin (m: Nat) (t: Tagged m): Pin m t

def need (p: (m: Nat) → Tagged m → Prop) (m: Nat) [t: Tagged m] (h: p m t): Pin m t := MkPin m t

def same [m: Nat] [t: Tagged m] (a b: Pin m t): Nat := 0

theorem usesNeed ∀ (p: (m: Nat) → Tagged m → Prop) (all: ∀ (t: Tagged 2) => p 2 t) (g: Nat → Nat) (n: Nat)
    (t: Tagged (g n))
    (e: g n = 2):
    0 = 0 :=
  let r := need p (g n) (rewrite e then all _)
  let k := same r (MkPin (g n) t)
  byComputing
