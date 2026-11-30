-- `type T = new B` (docs/proposals/microtypes-2.md, D3828 to D3831): a
-- distinct type around one value, built and matched by its name, printed as
-- its value, ordered and compared through its field, a `Map` key, and a
-- type of its own that a `Nat` or another id can't be passed as.

import Std (Map, Nat, Text)

type GuardId = new Nat
type UserId = new Text

-- Type parameters are allowed: one generic id type.
type Tagged (a: Type) = new a

-- With `with literals`, a numeral or a text literal where the type is
-- expected is the constructor applied to it.
type Seconds = new Nat with literals
type Label = new Text with literals

def guard: GuardId := GuardId 10
def guards: List GuardId := [99, 10, 42].map GuardId
def asleep: Map GuardId Nat := Map.fromList [(GuardId 10, 50), (GuardId 99, 30)]

def GuardId.next (id: GuardId): GuardId := match id with | GuardId n => GuardId (n + 1)

def answer (id: GuardId) (minute: Nat): Nat := id.value * minute

def timeout: Seconds := 30
def greeting: Label := "hello"

test "built and read" := guard.value == 10 ∧ (UserId "u1").value == "u1"
test "patterns" := guard.next == GuardId 11
test "let pattern" := (let GuardId n := guard; n) == 10
test "equality" := GuardId 10 == GuardId 10 ∧ GuardId 10 != GuardId 11
test "order" := guards.sort == [GuardId 10, GuardId 42, GuardId 99]
test "map key" := asleep.get (GuardId 99) == Some 30 ∧ asleep.get (GuardId 1) == None
test "the value comes out" := answer guard 3 == 30
test "printed as its value" := "guard #${guard}" == "guard #10" ∧ "${UserId "u1"}" == "u1"
test "inside a container, as written" :=
  "${[GuardId 1]}" == "[GuardId 1]" ∧ "${Some (UserId "u1")}" == "Some (UserId \"u1\")"
test "parameterised" := Tagged "x" == Tagged "x" ∧ "${[Tagged 5]}" == "[Tagged 5]"
test "literals" := timeout == Seconds 30 ∧ greeting.value == "hello" ∧ ([1, 2]: List Seconds) == [Seconds 1, Seconds 2]

-- The order is the field's: `a < b` is `a.value < b.value`, so a fact about
-- ids is a fact about numbers, which `arithmetic` reads.
theorem GuardId.lessValue ∀ (a b: GuardId) (h: a < b): a.value < b.value := h

theorem GuardId.lessTrans ∀ (a b c: GuardId) (h1: a < b) (h2: b < c): a < c := arithmetic [h1, h2]

-- `==` decides the fields' equation.
theorem GuardId.sameValue ∀ (a b: GuardId): (a == b) = (a.value == b.value) := byComputing
