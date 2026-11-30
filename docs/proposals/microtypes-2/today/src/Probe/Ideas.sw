namespace Probe.Ideas

import Std (List, Map, Option, Show)
import Probe.Works (GuardId, Seconds, five)

-- I1: a unit "literal" as a method on Nat.
def Nat.seconds (n: Nat): Seconds := { value = n }

test "5.seconds" := 5.seconds == five

-- I2: a hand-written constructor function.
def GuardId.of (n: Nat): GuardId := { value = n }

test "of" := [1, 2].map GuardId.of == [GuardId.of 1, GuardId.of 2]

-- I3: eta for the record spelling.
theorem eta ∀ (g: GuardId): { value = g.value } = g := byComputing

-- I4: a synonym is not distinct, and can't own an instance.
type Metres = Nat

def m1: Metres := 3

def mixed: Nat := m1 + 4

instance Metres.instShow: Show Metres := Show.fromText (m => "${mixed} m")

-- I5: an opaque definition as the type.
opaque def Token: Type := Nat

def Token.of (n: Nat): Token := n

-- I6: one generic id type with a phantom tag.
type Id (tag: Type) = { value: Nat }

type Guard = { id: Id Guard, naps: List Nat }

type Badge = { id: Id Badge }

def g1: Guard := { id = { value = 10 }, naps = [] }

def b1: Badge := { id = { value = 10 } }

def e21: Bool := g1.id == b1.id

test "phantom key" := (Map.fromList [(g1.id, 1)]).get { value = 10 } == Some 1

