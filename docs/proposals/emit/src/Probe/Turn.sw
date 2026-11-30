namespace Probe.Turn

import Std (Text)
import Probe.Emit (Emit)

type Monster = { name: Text, near: Bool, strength: Nat }
type Outcome = { moved: List Monster, damage: Nat }

-- Each monster attacks if it is near, and says so.
def actAll (outcome: Outcome): List Monster → {Emit Text} Outcome
  | [] => outcome
  | [monster, ..waiting] =>
    if monster.near then
      Emit.emit "The ${monster.name} hits you for ${monster.strength}."
      actAll { moved = [monster, ..outcome.moved], damage = outcome.damage + monster.strength } waiting
    else actAll { outcome | moved = [monster, ..outcome.moved] } waiting

def message (monsters: List Monster): Text :=
  let (outcome, events) := Emit.toList (() => actAll { moved = [], damage = 0 } monsters)
  Text.join events ' '

test "events" :=
  message [
    { name = "rat", near = True, strength = 1 },
    { name = "bat", near = False, strength = 2 },
    { name = "orc", near = True, strength = 3 }
  ]
    == "The rat hits you for 1. The orc hits you for 3."
