-- `new` makes a type of its own around one value: a `GuardId` holds a
-- `Nat`, but it isn't a `Nat`, and it isn't a `UserId`. Its name builds
-- one and matches one, and `.value` takes the value out.
import Std (List, Map, Nat, Text)

type GuardId = new Nat
type UserId = new Text

def asleep: Map GuardId Nat := Map.fromList [(GuardId 10, 50), (GuardId 99, 30)]

test "built and read" := (GuardId 10).value == 10
test "a map key" := asleep.get (GuardId 99) == Some 30
test "printed as its value" := "guard #${GuardId 10}" == "guard #10"
test "in a list, shown as written" := "${asleep.keys}" == "[GuardId 10, GuardId 99]"

-- Passing a plain number where a `GuardId` is wanted is an error that says
-- to write `GuardId 10`: `lookup 10` doesn't compile by accident. A type
-- whose author wants bare numbers says so.
type Seconds = new Nat with literals

def timeout: Seconds := 30

test "a numeral is a Seconds" := timeout == Seconds 30

-- `==` and `<` compare the values, so `a < b` is `a.value < b.value`, and a
-- proof about ids is a proof about numbers. At run time a `GuardId` is
-- just its number.
theorem GuardId.lessValue ∀ (a b: GuardId) (h: a < b): a.value < b.value := h

-- A unit wants arithmetic, but only the kind that makes sense: two
-- distances add to a distance, a number scales one, and one distance over
-- another is a plain number. `with arithmetic` gives exactly that, and
-- `a * b` is an error, since metres times metres isn't metres.
type Metres = new Nat with literals, arithmetic

def leg: Metres := 400
def lap: Metres := 2 * leg + 200

test "add and scale" := lap - leg == 600
test "a ratio is a number" := lap / leg == 2
test "lists of them sum" := [leg, lap].sum == 1400

-- `arithmetic` proves things about them as about numbers.
theorem Metres.addLess ∀ (a b c: Metres) (h: a < b): a + c < b + c := arithmetic

-- A range over a `new` type is a list of it: both ends are the type.
def Seconds.upTo (a b: Seconds): List Seconds := a ..< b

test "a range of seconds" := Seconds.upTo 3 5 == [Seconds 3, Seconds 4]
