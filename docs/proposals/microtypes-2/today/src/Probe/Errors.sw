namespace Probe.Errors

import Std (List, Map, Nat, Option)
import Probe.Works (GuardId, BadgeId, Seconds, Minutes, five, ten)

-- E1: a numeral where an id is expected.
def e1: GuardId := 10

-- E2: an annotated numeral.
def e2 := (10: GuardId)

-- E3: the mix-up the type is for (this error is wanted).
def badge: BadgeId := { value = 10 }
def e3: Bool := ten == badge

-- E4: a bare Nat where an id is expected (wanted).
def lookup (g: GuardId): Nat := g.value
def e4: Nat := lookup 10

-- E5: a record literal with nothing saying its type.
def e5 := { value = 10 }

-- E6: seconds plus minutes (wanted).
def twoMinutes: Minutes := { value = 2 }
def e6 := five + twoMinutes

-- E7: seconds plus a numeral.
def e7: Seconds := five + 1

-- E8: subtraction on a unit.
def e8: Seconds := five - five

-- E9: scaling a unit by a number.
def e9: Seconds := five * 3

-- E10: multiplying two units.
def e10 := five * five

-- E11: division of a unit by a number.
def e11: Seconds := five / 2

-- E12: sum of a list (List.sum is Nat's?).
def e12: Seconds := [five, five].sum

-- E13: an id used in arithmetic (Day 4's answer is guard * minute).
def e13: Nat := ten * 3

-- E14: positional construction.
def e14: GuardId := GuardId 10

-- E15: a constructor function by name.
def e15: GuardId := GuardId.mk 10

-- E16: mapping a list of numbers to ids.
def e16: List GuardId := [1, 2, 3].map (n => { value = n })

-- E17: a list literal of ids from numerals.
def e17: List GuardId := [1, 2, 3]

-- E18: a proof about seconds by arithmetic, with + on Seconds in the goal.
theorem e18 ∀ (a b: Seconds): a + b = b + a := arithmetic

-- E19: comparing through the derived order by arithmetic.
theorem e19 ∀ (a b: Seconds) (h: a < b): a.value < b.value := arithmetic
