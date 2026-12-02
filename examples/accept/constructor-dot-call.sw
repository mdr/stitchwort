-- A constructor is a value of its type, so it takes dot calls as any value
-- does: `BirthYear.valid "2002"` is `Key.valid BirthYear "2002"`, and
-- `Green.back + Blue.back` adds two `Color.back` calls. Only where nothing
-- else is called `BirthYear`: a namespace, type or definition of that name is
-- read as before (`type-named-like-constructor.sw`).

type Key = | BirthYear | IssueYear

def Key.valid (key: Key) (text: Text): Bool := match key with
  | BirthYear => text.length == 4
  | IssueYear => text.length == 4

test "a constructor's dot call" := BirthYear.valid "2002"

type Color = | Red | Green | Blue

def Color.back: Color -> Nat
  | Red => 0
  | Green => 1
  | Blue => 2

theorem backs: Green.back + Blue.back = 3 := byComputing

test "a chain" := Blue.back.toText == "2"
