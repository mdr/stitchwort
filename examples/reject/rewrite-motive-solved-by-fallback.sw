-- expect-error: E-REWRITE-MOTIVE
-- As in rewrite-motive-solved-later.sw, the `rewrite`'s goal holds `need`'s
-- implicit `t`, but here nothing solves it outright: the next line compares
-- two `dropPin` calls by their unfoldings, which never read `t`, so `t` only
-- gets a fallback (the theorem's `t: Tagged (g n)`), taken when the
-- declaration's term is finished. The kept motive is checked after that, so
-- the ill-formed motive is E-REWRITE-MOTIVE rather than the kernel's bare
-- type mismatch inside the `J`.

type Tagged: Nat → Type = | Tag (n: Nat): Tagged n

type Pin: (m: Nat) → Tagged m → Type = | MkPin (m: Nat) (t: Tagged m): Pin m t

def need (p: (m: Nat) → Tagged m → Prop) (m: Nat) [t: Tagged m] (h: p m t): Pin m t := MkPin m t

def dropPin [m: Nat] [t: Tagged m] (a: Pin m t): Nat := 0

theorem usesNeed ∀ (p: (m: Nat) → Tagged m → Prop) (all: ∀ (t: Tagged 2) => p 2 t) (g: Nat → Nat) (n: Nat)
    (t: Tagged (g n))
    (e: g n = 2):
    0 = 0 :=
  let r := need p (g n) (rewrite e then all _)
  let k: dropPin r = dropPin (MkPin (g n) t) := byComputing
  byComputing
