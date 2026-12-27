-- expect-error: E-UNKNOWN-FIELD
-- Only `bad` and `Bad` are reported. The theorems name them, and the first way of checking each fails with an error about them; another way gets it right.
import Std (Char, Eq, Nat)

def bad (n: Nat): Nat := n.nope

def Bad (n: Nat): Type := if n.nope then Nat else Char

type Pair = { left: Nat, right: Nat }

ability Src (t: Type) where
  next: () → {Src t} t

def natSrc(): {Src Nat} Nat := Src.next()

def pairSrc(): {Src Pair} Pair := Src.next()

--| Doesn't depend on `u`, so any type will do for it.
def Ph (u: Type) (n: Nat): Prop := n = n

theorem ph ∀ (p: () → {Src t} a) (n: Nat): Ph t n := byComputing

theorem phOf ∀ (f: t → Nat) (p: () → {Src t} a) (n: Nat): Ph t n := byComputing

--| First with `t` as `Char`, from the goal, which `natSrc` doesn't fit.
theorem anotherWay: Ph Char (bad 0) := ph natSrc (bad 0)

--| First with `pair` as a `Bad 0`, which has no fields to take apart.
theorem takenApart: Ph (Bad 0) 0 := phOf (pair => (let { left, right } := pair; left + right)) pairSrc 0
