-- Chapter 3: variants, records and pattern matching.
import Std (List, Map, Nat, Text)

-- begin variant
type Shape = | Circle (radius: Nat) | Rect (width: Nat) (height: Nat) | Dot

def Shape.area: Shape → Nat
  | Circle radius => 3 * radius * radius
  | Rect width height => width * height
  | Dot => 0

test "area" := (Rect 3 4).area == 12
-- end variant

-- begin recursive
type Expr =
  | Num (value: Int)
  | Add (left: Expr) (right: Expr)
  | Mul (left: Expr) (right: Expr)
  | Neg (inner: Expr)

def Expr.value: Expr → Int
  | Num n => n
  | Add a b => a.value + b.value
  | Mul a b => a.value * b.value
  | Neg e => -e.value

test "evaluate" := (Add (Num 2) (Mul (Num 3) (Neg (Num 4)))).value == -10
-- end recursive

-- begin environment
type Binding =
  | Bound (value: Int)
  | Function (body: Expr) (env: Map.Tree Text Binding)

def Binding.lookup (env: Map.Tree Text Binding) (name: Text): Option Binding := Map.Tree.get name env

def applyEnv: Map.Tree Text Binding := Map.Tree.insert "x" (Bound 1) Map.Tree.empty

test "a function holds its environment" :=
  Binding.lookup (Map.Tree.insert "f" (Function (Num 2) applyEnv) applyEnv) "f" == Some (Function (Num 2) applyEnv)
-- end environment

-- begin record
type Person = { name: Text, age: Nat }

def ada: Person := { name = "Ada", age = 36 }

def Person.birthday (person: Person): Person := { person | age = person.age + 1 }

def newborn (name: Text): Person := { name, age = 0 }

test "read a field" := ada.name == "Ada"
test "update" := ada.birthday.age == 37
test "the original is unchanged" := ada.age == 36
test "field punning" := (newborn "Grace").age == 0
-- end record

-- begin record-patterns
def Person.label: Person → Text
  | { name, age } => "${name} (${age})"

def isAdult: Person → Bool
  | { age, .. } => age ≥ 18

test "label" := ada.label == "Ada (36)"
-- end record-patterns

-- begin defaults
type Query = { text: Text, limit: Nat := 10, caseSensitive: Bool := False }

def simple: Query := { text = "tea" }

test "defaults fill in" := simple.limit == 10 ∧ ¬simple.caseSensitive
test "or are given" := ({ text = "tea", limit = 3 }: Query).limit == 3
-- end defaults

-- begin proof-fields
type Room = { width: Nat, height: Nat, wide: width ≠ 0, tall: height ≠ 0 }

def standard: Room := { width = 101, height = 103 }

def Room.of (width height: Nat): Option Room := if width ≠ 0 ∧ height ≠ 0 then Some { width, height } else None

test "a room needs a width" := (Room.of (width := 0) (height := 5)).isNone
-- end proof-fields

-- begin proof-fields-equal
test "rooms are compared by their data" := standard == { width = 101, height = 103 }

test "a different room" := standard ≠ { width = 101, height = 7 }
-- end proof-fields-equal

-- begin named-construction
type Event =
  | Meeting { title: Text, minutes: Nat := 30, room: Text }
  | Reminder (title: Text)

def standup: Event := Meeting { title = "Standup", room = "Blue" }
def review: Event := Meeting { title = "Review", minutes = 60, room = "Red" }

def Event.length: Event → Nat
  | Meeting { minutes, .. } => minutes
  | Reminder _ => 0

test "default minutes" := standup.length == 30
-- end named-construction

-- begin braces-argument
def found: Option Person := Some { name = "Ada", age = 36 }

def nameOr (fallback: Text): Option Person → Text
  | Some { name, .. } => name
  | None => fallback

test "braces are a record argument" := nameOr "nobody" found == "Ada"
-- end braces-argument

-- begin shared-fields
test "every Event has a title" := review.title == "Review"

def retitled: Event := { standup | title = "Daily" }

test "shared-field update" := retitled.title == "Daily" ∧ retitled.length == 30
-- end shared-fields

-- begin nested-patterns
def firstTwo: List Nat → Text
  | [] => "nothing"
  | [x] => "just ${x}"
  | [x, y, ..rest] => "${x} and ${y}, then ${rest.length} more"

test "list patterns" := firstTwo [1, 2, 3, 4] == "1 and 2, then 2 more"

def simplify: Expr → Expr
  | Add (Num 0) e => simplify e
  | Mul (Num 1) e => simplify e
  | Neg (Neg e) => simplify e
  | e => e

test "nested patterns" := simplify (Add (Num 0) (Neg (Neg (Num 5)))) == Num 5
-- end nested-patterns

-- begin list-items
def command (verbose: Bool) (files: List Text): List Text := ["build", if verbose => "--verbose", ..files, "--done"]

test "a guarded item" := command False ["a.sw"] == ["build", "a.sw", "--done"]
test "with it" := command True [] == ["build", "--verbose", "--done"]
-- end list-items

-- begin spread-containers
def run (output: Option Text) (files: List Text): List Text := ["run", ..output, ..files]

test "with no output" := run None ["a.sw"] == ["run", "a.sw"]
test "with one" := run (Some "out.js") ["a.sw"] == ["run", "out.js", "a.sw"]
-- end spread-containers

-- begin or-patterns
type Colour = | Red | Yellow | Green | Blue

def Colour.isWarm: Colour → Bool
  | Red | Yellow => True
  | Green | Blue => False

def keyMove (key: Char): Option Text :=
  key
    |> match some
      | 'k' | 'w' => "north"
      | 'j' | 's' => "south"

test "or-patterns" := Colour.isWarm Yellow ∧ ¬Colour.isWarm Blue ∧ keyMove 'w' == Some "north" ∧ keyMove 'x' == None

type Payment = | Cash (amount: Nat) | Card (amount: Nat) | Voucher

def Payment.paid: Payment → Nat
  | Cash amount | Card amount => amount
  | Voucher => 0

test "binding or-patterns" := [Cash 5, Card 7, Voucher].map .paid == [5, 7, 0]
-- end or-patterns

-- begin text-patterns
type Keyword = | Def | Theorem | Match

def keyword (word: Text): Option Keyword :=
  word
    |> match some
      | "def" => Def
      | "theorem" => Theorem
      | "match" => Match

def afterArrow: List Char → Option (List Char) := match some | "->" ++ more => more

def flagName: Text → Option Text
  | "--" => None
  | "--" ++ name => Some name
  | _ => None

test "text patterns" :=
  keyword "theorem" == Some Theorem ∧ keyword "the" == None ∧ afterArrow "->x".toList == Some ['x']

test "prefix patterns" := flagName "--all" == Some "all" ∧ flagName "--" == None ∧ flagName "-a" == None
-- end text-patterns

-- begin match
def compareAges (a b: Person): Text := match Ord.compare a.age b.age with
  | Less => "${a.name} is younger"
  | Equal => "the same age"
  | Greater => "${a.name} is older"

def both (x y: Option Nat): Option Nat := match x, y with
  | Some a, Some b => Some (a + b)
  | _, _ => None
-- end match

-- begin impossible
def Shape.hasArea: Shape → Bool
  | Dot => False
  | _ => True

def Shape.width (shape: Shape) (h: shape.hasArea): Nat := match shape with
  | Circle radius => 2 * radius
  | Rect width _ => width

test "width" := (Rect 3 4).width byComputing == 3
-- end impossible

-- begin let-patterns
def divide (n: Nat): Text :=
  let (quotient, remainder) := (n / 7, n % 7)
  "${n} = 7 * ${quotient} + ${remainder}"

def total (pairs: List (Text, Nat)): Nat := pairs.foldLeft 0 (sum (_, n) => sum + n)

test "let pattern" := divide 23 == "23 = 7 * 3 + 2"
test "lambda pattern" := total [("a", 1), ("b", 2)] == 3
-- end let-patterns

-- begin guards
def grade: Nat → Text
  | score if score >= 90 => "distinction"
  | score if score >= 50 => "pass"
  | _ => "fail"

test "conditions on cases" := grade 95 == "distinction" ∧ grade 60 == "pass" ∧ grade 10 == "fail"

def share (total parts: Nat): Nat := match total, parts with
  | amount, count if count != 0 => amount / count
  | amount, _ => amount

test "a condition picks the arm" := share 12 4 == 3 ∧ share 12 0 == 12
-- end guards

-- begin repeats
type Requirement = | AnyColour | Exactly (colour: Colour) | Clash

def Requirement.merge: Requirement → Requirement → Requirement
  | AnyColour, other => other
  | other, AnyColour => other
  | Exactly c, Exactly c => Exactly c
  | _, _ => Clash

test "the same colour" := (Exactly Red).merge (Exactly Red) == Exactly Red
test "two colours clash" := (Exactly Red).merge (Exactly Blue) == Clash
-- end repeats

-- begin synonyms
type Grid = List (List Nat)

def Grid.width (grid: Grid): Nat := grid.map .length |> .maximum |> .getOrElse 0

test "a synonym is the type it names" := ([[1, 2, 3], [4]]: Grid).width == 3

def rows: List (List Nat) := [[1, 2], [3]]

test "found where the type doesn't say Grid" := rows.width == 2
-- end synonyms

-- begin option
def findAdult (people: List Person): Option Person := people.find isAdult

def adultName (people: List Person): Text := match findAdult people with
  | Some person => person.name
  | None => "nobody"

test "found" := adultName [newborn "Bo", ada] == "Ada"
test "with helpers" := (findAdult []).map .name |> .getOrElse "nobody" == "nobody"
-- end option

-- begin new-types
type GuardId = new Nat
type UserId = new Text

def guards: List GuardId := [99, 10, 42].map GuardId

def GuardId.next (id: GuardId): GuardId := match id with | GuardId n => GuardId (n + 1)

def naps: Map GuardId Nat := Map.fromList [(GuardId 10, 50), (GuardId 99, 30)]

test "built and read by name" := (GuardId 10).next.value == 11
test "compared and ordered by the value" := guards.sort == [GuardId 10, GuardId 42, GuardId 99]
test "a map key" := naps.get (GuardId 99) == Some 30
test "printed as the value" := "guard #${GuardId 10}, user ${UserId "u1"}" == "guard #10, user u1"
test "in a list, as written" := "${[GuardId 1]}" == "[GuardId 1]"
-- end new-types

-- begin new-literals
type Seconds = new Nat with literals

def timeout: Seconds := 30

test "a numeral is a Seconds" := timeout == Seconds 30
-- end new-literals

-- begin new-arithmetic
theorem Seconds.lessTrans ∀ (a b c: Seconds) (h1: a < b) (h2: b < c): a < c := arithmetic
theorem Seconds.sameValue ∀ (a b: Seconds) (h: a.value = b.value): a = b := arithmetic
theorem Seconds.gap ∀ (a b: Seconds) (h: a.value + 3 < b.value): a < b := arithmetic
-- end new-arithmetic

-- begin new-units
type Metres = new Nat with literals, arithmetic

def leg: Metres := 400
def lap: Metres := 2 * leg + 200

test "two of them add, and a number scales one" := lap - leg == 600
test "one over another is a plain number" := lap / leg == 2
test "a list of them sums" := [leg, lap].sum == 1400

theorem Metres.addComm ∀ (a b: Metres): a + b = b + a := arithmetic
theorem Metres.addLess ∀ (a b c: Metres) (h: a < b): a + c < b + c := arithmetic
-- end new-units

-- begin new-ranges
def Seconds.upTo (a b: Seconds): List Seconds := a ..< b

test "a range of seconds" := Seconds.upTo 3 5 == [Seconds 3, Seconds 4]
test "through, a comprehension" := [for s in Seconds 1 ..= Seconds 3, if s.value ≠ 2 => s] == [Seconds 1, Seconds 3]
-- end new-ranges
