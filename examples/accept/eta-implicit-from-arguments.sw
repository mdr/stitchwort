-- An implicit fixed only by an argument of a call that eta by shape opens
-- (SW-5454). `first k p` takes the pair apart and never reads `k`, so it
-- computes to `p.fst` whatever `k` is, and comparing what the two calls
-- compute to says nothing about `?k`. The calls' arguments say it is `k`.
import Std (Parse)

def first (k: Nat) (p: (Nat, Bool)): Nat := match p with | (x, _) => x

theorem firstSame ∀ [k: Nat] (p: (Nat, Bool)): first k p = first k p := byComputing

theorem direct ∀ (k: Nat) (p: (Nat, Bool)): first k p = first k p := firstSame p

-- The call meets a call of another definition that unfolds to it.
def wrap (k: Nat) (p: (Nat, Bool)): Nat := first k p

def Holds (f: () → Nat): Prop := f() = f()

theorem holdsAll ∀ [f: () → Nat]: Holds f := byComputing

theorem firstHolds ∀ [k: Nat] (p: (Nat, Bool)): Holds (() => first k p) := holdsAll

theorem chain ∀ [j: (Nat, Bool) → Nat]
    (rest: ∀ (p: (Nat, Bool)) => Holds (() => j p)) (p: (Nat, Bool)):
    Holds (() => j p) :=
  rest p

theorem throughWrap ∀ (k: Nat) (p: (Nat, Bool)): Holds (() => wrap k p) := chain (q => firstHolds q) p

-- The call is deep in an argument, a parser run by `Parse.runFrom` in the
-- unfolding of `Parse.Follows`: the shape of the formatter's
-- `followsListItemsEnd`.
def items (k: Nat) (p: (Nat, Bool)): {Parse Nat} Nat := match p with | (x, _) => x

def start (): {Parse Nat} (Nat, Bool) := (1, True)

def whole (k: Nat): {Parse Nat} Nat := items k (start())

theorem wholeFollows ∀ (k: Nat) (starts: Parse.Follows (x y => x = y) (x y => x = y) start start)
    (itemsFollow: ∀ [k1 k2: Nat] (p q: (Nat, Bool)) => p = q
      → Parse.Follows (x y => x = y) (x y => x = y) (() => items k1 p) (() => items k2 q)):
    Parse.Follows (x y => x = y) (x y => x = y) (() => whole k) (() => whole k) :=
  Parse.followsThen starts (p q same => itemsFollow p q same)
