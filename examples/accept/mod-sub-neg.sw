-- `-` and prefix `-` on `Mod n`, through its `Sub` and `Neg` instances
-- (docs/proposals/subtraction.md), with the generic lemmas of std/Sub/Sub.sw.
import Std (Int, Mod, Neg, Sub)

theorem wrapsSub: (Mod.ofNat 5: Mod 100) - Mod.ofNat 7 = Mod.ofNat 98 := byComputing
theorem wrapsNeg: -(Mod.ofNat 30: Mod 100) = Mod.ofNat 70 := byComputing
theorem natStops: (5: Nat) - 7 = 0 := byComputing

-- The functions are the instances' fields.
theorem isSub ∀ (i j: Mod 12): i - j = Mod.sub i j := byComputing
theorem isNeg ∀ (i: Mod 12): -i = Mod.neg i := byComputing

-- The generic lemmas hold at `Mod n` for every `n`.
theorem backAgain ∀ (i j: Mod n): (i + j) - j = i := Sub.addSub i j
theorem selfZero ∀ (i: Mod n): i - i = Mod.zero := Sub.subSelf i
theorem subIsAddNeg ∀ (i j: Mod n): i - j = i + -j := Neg.subEqAddNeg i j
theorem subThenAdd ∀ (i j: Mod n): (i - j) + j = i := Neg.subAdd i j
theorem twice ∀ (i: Mod n): -(-i) = i := Neg.negNeg i

-- A generic function over any type with `Sub`.
def gap [auto sub: Sub a] (later earlier: a): a := later - earlier

test "a gap on a dial" := (gap (Mod.ofNat 3: Mod 100) (Mod.ofNat 10)).value == 93
test "a gap on numbers" := gap (3: Int) 10 == -7 ∧ gap (10: Nat) 3 == 7 ∧ gap (3: Nat) 10 == 0
test "turning back" := (-(Mod.ofNat 1: Mod 100)).value == 99
