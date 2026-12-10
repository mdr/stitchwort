-- Chapter 5: interfaces, instances, and what every type gets for free.
import Std (
  Add,
  Eq,
  Field,
  Int,
  Iso,
  List,
  Nat,
  Neg,
  Option,
  Ord,
  Rat,
  Result,
  Set,
  Show,
  Sub,
  Text,
  Union,
  VectorSpace
)

-- begin derived
type Suit = | Clubs | Diamonds | Hearts | Spades

type Card = { rank: Nat, suit: Suit }

def aceOfSpades: Card := { rank = 14, suit = Spades }
def twoOfClubs: Card := { rank = 2, suit = Clubs }

test "equality" := aceOfSpades == aceOfSpades ∧ aceOfSpades ≠ twoOfClubs
test "order: fields left to right" := twoOfClubs < aceOfSpades
test "constructors in declared order" := List.sort [Spades, Clubs, Hearts] == [Clubs, Hearts, Spades]
test "text" := "${twoOfClubs}" == "{ rank = 2, suit = Clubs }"
-- end derived

-- begin derived-together
type Expr = | Number (n: Nat) | Block (statements: List Statement)

type Statement = | Let (name: Text) (value: Expr) | Bare (value: Expr)

def program: Expr := Block [Let "x" (Number 1), Bare (Number 2)]

test "types that refer to each other" := program == Block [Let "x" (Number 1), Bare (Number 2)]
test "and their order" := Number 9 < program
test "and their text" := "${program}" == "Block [Let \"x\" (Number 1), Bare (Number 2)]"
-- end derived-together

-- begin enum-index
def Suit.next (s: Suit): Option Suit := Suit.fromIndex ((s.index + 1) % Suit.count)

test "numbered in declared order" := Suit.Hearts.index == 2 ∧ Suit.count == 4
test "and back" := Suit.fromIndex 3 == Some Spades ∧ Suit.fromIndex 4 == None
test "round the end" := Suit.Spades.next == Some Clubs

theorem sameSuit ∀ (a b: Suit) (h: a.index = b.index): a = b := Suit.indexInjective a b h
-- end enum-index

-- begin enum-step
def Suit.previous (s: Suit): Suit := s.before 1

test "a step on" := Suit.Clubs.after 2 == Hearts
test "wraps round" := Suit.Spades.after 1 == Clubs ∧ Suit.Clubs.before 1 == Spades
test "more than a turn" := Suit.Diamonds.after 9 == Hearts

theorem backAgain ∀ (s: Suit): s.after 3 |>.before 3 = s := Suit.beforeAfter s 3
-- end enum-step

-- begin interface
interface Describe (a: Type) = { describe: a → Text }

instance Suit.instDescribe: Describe Suit := {
  describe = suit =>
    match suit with
      | Clubs => "♣"
      | Diamonds => "♦"
      | Hearts => "♥"
      | Spades => "♠"
}

instance Card.instDescribe: Describe Card := { describe = card => "${card.rank}${Describe.describe card.suit}" }

test "describe a card" := Describe.describe aceOfSpades == "14♠"
-- end interface

-- begin auto
def describeAll [auto describer: Describe a] (items: List a): Text := Text.join (items.map Describe.describe) ' '

test "the instance is found from the type" := describeAll [aceOfSpades, twoOfClubs] == "14♠ 2♣"
-- end auto

-- begin instance-with-context
instance Describe.instList [auto Describe a]: Describe (List a) := { describe = items => "[${describeAll items}]" }

test "instances for containers" := Describe.describe [[twoOfClubs], [aceOfSpades]] == "[[2♣] [14♠]]"
-- end instance-with-context

-- begin named-alternative
def plain: Describe Suit := { describe = suit => "${suit}" }

test "passing another by name" := describeAll [describer := plain] [Hearts, Spades] == "Hearts Spades"
-- end named-alternative

-- begin custom-show
type Celsius = { degrees: Int }

instance Celsius.instShow: Show Celsius := Show.fromText (temperature => "${temperature.degrees}°C")

def freezing: Celsius := { degrees = 0 }

test "custom text" := "${freezing}" == "0°C"
test "inside a list" := "${[freezing]}" == "[0°C]"
-- end custom-show

-- begin determined
interface Contents (c: Type) (item: Type) = { contents: c → List item }

type Hand = { cards: List Card }

instance Hand.instContents: Contents Hand Card := { contents = hand => hand.cards }

instance Contents.instOption: Contents (Option a) a := {
  contents = match
    | Some x => [x]
    | None => []
}

def howMany [auto contents: Contents c item] (container: c): Nat := (Contents.contents container).length

def hand: Hand := { cards = [aceOfSpades, twoOfClubs] }

test "count what's inside" := howMany hand == 2 ∧ howMany (Some 3) == 1
test "the item type comes from the instance" := (Contents.contents hand).map .suit == [Spades, Clubs]
-- end determined

-- begin determined-by-context
instance Contents.instList [auto inner: Contents c item]: Contents (List c) item :=
  { contents = containers => containers.flatMap Contents.contents }

test "a list of hands holds cards" := howMany [hand, hand] == 4
-- end determined-by-context

-- begin type-constructor
interface Container (f: Type → Type) = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (x: f a) => map x (y => y) = x
}

instance optionContainer: Container Option := { map = Option.map, mapId = match | None | Some _ => byComputing }

instance resultContainer: Container (a => Result a e) :=
  { map = Result.map, mapId = match | Ok _ | Err _ => byComputing }

def addOne [f: Type → Type] [auto container: Container f] (x: f Nat): f Nat := Container.map x (n => n + 1)

test "the same code on two containers" :=
  addOne [f := Option] (Some 1) == Some 2 ∧ addOne [f := a => Result a Text] (Ok 1) == Ok 2
-- end type-constructor

-- begin custom-order
def highestFirst (cards: List Card): List Card := cards.sortBy (a b => Ord.compare b.rank a.rank)

test "sort another way" := highestFirst [twoOfClubs, aceOfSpades] == [aceOfSpades, twoOfClubs]
test "sort by a key" := [aceOfSpades, twoOfClubs].sortOn .suit == [twoOfClubs, aceOfSpades]
-- end custom-order

-- begin add
type Vector = { dx: Int, dy: Int }

instance Vector.instAdd: Add Vector := {
  zero = { dx = 0, dy = 0 },
  add = a b => { dx = a.dx + b.dx, dy = a.dy + b.dy },
  zeroAdd = v => Vector.ext { dx = 0 + v.dx, dy = 0 + v.dy } v (Int.zeroAdd v.dx) (Int.zeroAdd v.dy),
  assoc = u v w =>
    Vector.ext
      { dx = u.dx + v.dx + w.dx, dy = u.dy + v.dy + w.dy }
      { dx = u.dx + (v.dx + w.dx), dy = u.dy + (v.dy + w.dy) }
      (Int.addAssoc u.dx v.dx w.dx)
      (Int.addAssoc u.dy v.dy w.dy),
  comm = u v =>
    Vector.ext
      { dx = u.dx + v.dx, dy = u.dy + v.dy }
      { dx = v.dx + u.dx, dy = v.dy + u.dy }
      (Int.addComm u.dx v.dx)
      (Int.addComm u.dy v.dy)
}

def moves: List Vector := [{ dx = 1, dy = 2 }, { dx = -3, dy = 1 }]

test "sum uses Add" := moves.sum == { dx = -2, dy = 3 }
-- end add

-- begin sub
instance Vector.instSub: Sub Vector := {
  add = Vector.instAdd,
  sub = a b => { dx = a.dx - b.dx, dy = a.dy - b.dy },
  addSub = u v =>
    Vector.ext { dx = u.dx + v.dx - v.dx, dy = u.dy + v.dy - v.dy } u (Int.addSub u.dx v.dx) (Int.addSub u.dy v.dy)
}

def from: Vector := { dx = 1, dy = 2 }
def to: Vector := { dx = 4, dy = -2 }

test "minus uses Sub" := to - from == { dx = 3, dy = -4 }

def there [auto sub: Sub a] (start step: a): a := start + step - step

test "there and back" := there from to == from ∧ there 2 5 == 2
-- end sub

-- begin neg
instance Vector.instNeg: Neg Vector := {
  sub = Vector.instSub,
  neg = v => { dx = -v.dx, dy = -v.dy },
  addNeg = v =>
    Vector.ext { dx = v.dx + -v.dx, dy = v.dy + -v.dy } { dx = 0, dy = 0 } (Int.addNeg v.dx) (Int.addNeg v.dy)
}

test "minus in front uses Neg" := -to == { dx = -4, dy = 2 } ∧ from + -to == from - to

def bounce [auto neg: Neg a] (start step: a): a := start + step + -step

test "bounce" := bounce from to == from ∧ bounce (2: Int) 5 == 2
-- end neg

-- begin union
def warm: Set Text := ["red", "orange", "yellow"].toSet
def bright: Set Text := ["yellow", "white"].toSet

test "union and intersection" :=
  warm ∪ bright == ["orange", "red", "white", "yellow"].toSet ∧ warm ∩ bright == ["yellow"].toSet

type Palette = { colours: Set Text }

def Palette.of (colours: Set Text): Palette := { colours = colours }

instance Palette.instUnion: Union Palette := {
  union = a b => Palette.of (a.colours ∪ b.colours),
  unionAssoc = a b c => Eq.cong Palette.of (Set.unionAssoc a.colours b.colours c.colours),
  unionComm = a b => Eq.cong Palette.of (Set.unionComm a.colours b.colours),
  unionSelf = match | { colours = c } => Eq.cong Palette.of (Set.unionSelf c)
}

test "a palette of both" := (Palette.of warm ∪ Palette.of bright).colours.size == 4
-- end union

-- begin vector-space
def double [auto field: Field k] [auto space: VectorSpace d k] (x: d): d := VectorSpace.scale (Mul.one + Mul.one) x

test "a rational number is a vector over the rationals" := double (Rat.fraction 1 3) == Rat.fraction 2 3
-- end vector-space

-- begin transport
type Point = { x: Rat, y: Rat }

instance Point.instVectorSpace: VectorSpace Point Rat := VectorSpace.transport Point.iso

test "a point adds, subtracts and scales as the pair does" :=
  let p: Point := { x = 1, y = 3 }
  p + p == { x = 2, y = 6 } ∧ p - p == Add.zero ∧ -p == { x = -1, y = -3 } ∧ VectorSpace.scale 2 p == { x = 2, y = 6 }
-- end transport
