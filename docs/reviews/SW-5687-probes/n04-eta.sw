import Std (Nat)
type GuardId = new Nat
type Minute = new Nat
theorem ok ∀ (g: GuardId): GuardId g.value = g := byComputing
theorem bad1 ∀ (g h: GuardId): g = h := byComputing
theorem bad2: GuardId 1 = GuardId 2 := byComputing
theorem bad3 ∀ (g: GuardId): g = GuardId 0 := byComputing
def confuse (g: GuardId): Minute := g
def confuse2 (g: GuardId): Minute := Minute g
theorem bad4: (GuardId 1 == GuardId 2) = True := byComputing
theorem bad5: (GuardId 1 < GuardId 1) = True := byComputing
type IsG: GuardId → Type = | G1: IsG (GuardId 1)
def bad6: IsG (GuardId 1) → Void
  | ()
def ok2: IsG (GuardId 2) → Void
  | ()
