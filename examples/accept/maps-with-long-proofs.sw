-- A map's proof that its keys are in order holds the proof of each map it was
-- made from, twice, so a few inserts on one key make a map of one entry whose
-- proofs are millions of parts once computed. A proof that writes such a map
-- into its term writes each of those as a field of the call that made the map
-- (SW-9407).
import Std (List, Map, Nat, Set)

def doubledMap (turns: Nat): Map Nat Nat := match turns with
  | Zero => Map.empty
  | Succ fewer => (doubledMap fewer).insert 1 turns

theorem rewritten ∀ (n: Nat) (h: doubledMap 12 = doubledMap n): (doubledMap 12).size = (doubledMap n).size := rewrite h

theorem rewrittenAt ∀ (n: Nat)
    (h: doubledMap 12 = doubledMap n)
    (one: (doubledMap 12).size = 1):
    (doubledMap n).size = 1 :=
  rewrite h at one

theorem inCalc ∀ (n: Nat) (h: doubledMap 12 = doubledMap n): (doubledMap n).size = 1 := calc (doubledMap n).size
  _ = (doubledMap 12).size := rewrite h
  _ = 1 := byComputing

theorem split ∀ (b: Bool) (n: Nat) (h: doubledMap 12 = (if b then doubledMap n else Map.empty)): b = True := cases

def parities (turns: Nat): Set Nat := match turns with
  | Zero => Set.empty
  | Succ fewer => (parities fewer).insert (turns % 2)

theorem setRewritten ∀ (n: Nat) (h: parities 14 = parities n) (two: (parities n).size = 2): (parities 14).size = 2 :=
  rewrite h then two

theorem setSplit ∀ (b: Bool) (n: Nat) (h: parities 14 = (if b then parities n else Set.empty)): b = True := cases

-- A record with a proof in it, which the next one uses twice.
type Even = { half: Nat, whole: Nat, twice: half + half = whole }

theorem next ∀ (half whole: Nat) (one again: half + half = whole): (half + 1) + (half + 1) = whole + 2 :=
  rewrite <- one then arithmetic

def after (even: Even): Even :=
  { half = even.half + 1, whole = even.whole + 2, twice = next even.half even.whole even.twice even.twice }

def evens (turns: Nat): Even := match turns with
  | Zero => { half = 0, whole = 0, twice = byComputing }
  | Succ fewer => after (evens fewer)

theorem recordRewritten ∀ (n: Nat) (h: evens 24 = evens n): (evens 24).half = (evens n).half := rewrite h
