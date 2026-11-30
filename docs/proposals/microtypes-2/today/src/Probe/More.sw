namespace Probe.More

import Std (Add, List, Map, Nat, Option, Show)
import Probe.Works (GuardId, BadgeId, Seconds, Minutes, five, ten)

def e2: GuardId := (10: GuardId)

def e5: Nat :=
  let g := { value = 10 }
  7

def twoMinutes: Minutes := { value = 2 }
def e6: Seconds := five + twoMinutes

def e10: Seconds := five * five

-- The other spelling that exists today: a data type with one constructor.
type RoomId = | Room (number: Nat)

type DoorId = | Door (number: Nat)

def lobby: RoomId := Room 1

def RoomId.number: RoomId → Nat
  | Room n => n

def rooms: Map RoomId Text := Map.fromList [(Room 1, "lobby"), (Room 2, "vault")]

test "constructor literal" := lobby == Room 1
test "constructor key" := rooms.get (Room 2) == Some "vault"
test "constructor show" := "${lobby}" == "Room 1"
test "constructor list" := [1, 2, 3].map Room == [Room 1, Room 2, Room 3]
test "pattern" := (match lobby with | Room n => n) == 1

def e20: Bool := lobby == Door 1

-- The same name for the type and its constructor?
type Feet = | Feet (n: Nat)

def sixFeet: Feet := Feet 6

-- Proofs: commutativity through ext, the order through its definition.
theorem addComm ∀ (a b: Seconds): a + b = b + a := Seconds.ext _ _ (Nat.addComm a.value b.value)

theorem addComm2 ∀ (a b: Seconds): a + b = b + a := Add.comm a b

theorem ltValue ∀ (a b: Seconds) (h: a < b): a.value < b.value := h

theorem ltValue2 ∀ (a b: Seconds) (h: a < b): a.value < b.value := byComputing
