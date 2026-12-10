# 5. Interfaces

An **interface** names operations a type can support, like a Scala trait used as a type class, or a Rust trait. An **instance** says how one type supports it. A function asks for an instance with an `auto` parameter, and the compiler finds it from the type, so callers don't pass it.

## What every type gets

Before writing interfaces of your own, know what you get for free. Every data type and record you declare gets, when its fields have them too:

- `==` and `!=` (the `DecEq` interface);
- an order, `<`, `<=`, `Ord.compare`, and so `List.sort` and use as a `Map` key (the `Ord` interface): constructors in the order they're declared, then fields left to right;
- text for `${…}` (the `Show` interface), in the form you'd write the value in source;
- if it isn't recursive, a list of all its values, `Finite.all` (the `Finite` interface), which lets a statement about every value be checked by computing it;
- if it's an enumeration (no constructor has fields), each value's number and the way back: `T.index`, `T.count` and `T.fromIndex` (below).

There's no `deriving` clause to write:

<!-- snippet: interfaces.sw#derived -->
```stitchwort
type Suit = | Clubs | Diamonds | Hearts | Spades

type Card = { rank: Nat, suit: Suit }

def aceOfSpades: Card := { rank = 14, suit = Spades }
def twoOfClubs: Card := { rank = 2, suit = Clubs }

test "equality" := aceOfSpades == aceOfSpades ∧ aceOfSpades ≠ twoOfClubs
test "order: fields left to right" := twoOfClubs < aceOfSpades
test "constructors in declared order" := List.sort [Spades, Clubs, Hearts] == [Clubs, Hearts, Spades]
test "text" := "${twoOfClubs}" == "{ rank = 2, suit = Clubs }"
```

Types that refer to each other, as a syntax tree's do, get them too, and so does a type inside a list, an option or another type of yours:

<!-- snippet: interfaces.sw#derived-together -->
```stitchwort
type Expr = | Number (n: Nat) | Block (statements: List Statement)

type Statement = | Let (name: Text) (value: Expr) | Bare (value: Expr)

def program: Expr := Block [Let "x" (Number 1), Bare (Number 2)]

test "types that refer to each other" := program == Block [Let "x" (Number 1), Bare (Number 2)]
test "and their order" := Number 9 < program
test "and their text" := "${program}" == "Block [Let \"x\" (Number 1), Bare (Number 2)]"
```

An enumeration numbers its constructors from 0 in the order they're declared, the order `<` uses: `s.index`, the number of constructors `Suit.count`, and `Suit.fromIndex i`, `Some` of the constructor numbered `i` or `None` past the end. Lemmas come with them, ready to use in a proof: `Suit.indexLt` (an index is below the count), `Suit.indexInjective` (the same index means the same value), `Suit.fromIndexIndex` and `Suit.indexFromIndex` (the two ways round), `Suit.fromIndexBelow` (`fromIndex` is `Some` below the count), `Suit.lessIndex` (`a < b ↔ a.index < b.index`) and `Suit.allLength` (`Finite.all` has `count` values). They are proved without splitting into cases, so they hold for an enumeration of any size. A module that declares one of these names for its type itself keeps its own, and the type gets none of them.

<!-- snippet: interfaces.sw#enum-index -->
```stitchwort
def Suit.next (s: Suit): Option Suit := Suit.fromIndex ((s.index + 1) % Suit.count)

test "numbered in declared order" := Suit.Hearts.index == 2 ∧ Suit.count == 4
test "and back" := Suit.fromIndex 3 == Some Spades ∧ Suit.fromIndex 4 == None
test "round the end" := Suit.Spades.next == Some Clubs

theorem sameSuit ∀ (a b: Suit) (h: a.index = b.index): a = b := Suit.indexInjective a b h
```

An enumeration also steps round its constructors: `s.after k` is the constructor `k` places on, `s.before k` the one `k` places back, and both wrap round the end, so there's always an answer and `k` can be any number. `s.after k` has index `(s.index + k) % Suit.count` (`Suit.afterIndex`). The lemmas are `Suit.afterCount` (a whole turn is no step), `Suit.afterZero`, `Suit.afterAfter` (`(s.after j).after k = s.after (j + k)`), `Suit.afterMod` (only `k % Suit.count` matters), `Suit.beforeAfter` and `Suit.afterBefore` (one undoes the other), `Suit.beforeZero` and `Suit.beforeIndex`. A turn of a compass is then `h.after 1`, `h.before 1` and `h.after 2`.

<!-- snippet: interfaces.sw#enum-step -->
```stitchwort
def Suit.previous (s: Suit): Suit := s.before 1

test "a step on" := Suit.Clubs.after 2 == Hearts
test "wraps round" := Suit.Spades.after 1 == Clubs ∧ Suit.Clubs.before 1 == Spades
test "more than a turn" := Suit.Diamonds.after 9 == Hearts

theorem backAgain ∀ (s: Suit): s.after 3 |>.before 3 = s := Suit.beforeAfter s 3
```

A type gets none of these when one of its fields can't have it. A function can't be compared, so a record with a function field has no `==`, and the error says why:

<!-- snippet: errors/no-instance.sw -->
```stitchwort
type Rule = { name: Text, applies: Nat → Bool }

def sameRule (a b: Rule): Bool := a == b
```

<!-- output: check errors/no-instance.sw -->
```text
[E-INSTANCE-NONE] Error: no `DecEq` instance for `Rule`
   ╭─[ errors/no-instance.sw:3:35 ]
   │
 3 │ def sameRule (a b: Rule): Bool := a == b
   │                                   ───┬──
   │                                      ╰──── this needs `DecEq Rule`
   │
   │ Note 1: `==` isn't derived for `Rule`: its field `applies` is a function, and functions can't be compared
   │
   │ Note 2: an instance of `DecEq` for `Rule` can be declared in `Main`
───╯
1 error: in `sameRule`
```

## Declaring an interface

An interface is a record type with a type parameter, whose fields are its operations. An instance is a definition marked `instance`, whose value is a record of the operations:

<!-- snippet: interfaces.sw#interface -->
```stitchwort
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
```

`Describe.describe` is the operation, found for the type of its argument. Instances are named, by convention `Type.instInterface`. There is at most one instance of an interface for a type, and it lives with the interface or with the type (in the same file, or the same namespace in a project), so it is always the same one wherever the type is used.

## Asking for an instance: `auto`

A function that works for any type with an instance takes an `[auto …]` parameter. Callers don't pass it; the compiler finds the instance for the type at hand:

<!-- snippet: interfaces.sw#auto -->
```stitchwort
def describeAll [auto describer: Describe a] (items: List a): Text := Text.join (items.map Describe.describe) ' '

test "the instance is found from the type" := describeAll [aceOfSpades, twoOfClubs] == "14♠ 2♣"
```

An instance can itself need instances of the types inside it, so one declaration covers lists of anything describable:

<!-- snippet: interfaces.sw#instance-with-context -->
```stitchwort
instance Describe.instList [auto Describe a]: Describe (List a) := { describe = items => "[${describeAll items}]" }

test "instances for containers" := Describe.describe [[twoOfClubs], [aceOfSpades]] == "[[2♣] [14♠]]"
```

`[auto Describe a]`, without a name, also works when you never need to refer to the instance.

## Another instance, by name

Sometimes a type needs to be described, compared or sorted in another way. Write the alternative as a plain `def` of the interface's type. `auto` never finds it; pass it by name where you want it:

<!-- snippet: interfaces.sw#named-alternative -->
```stitchwort
def plain: Describe Suit := { describe = suit => "${suit}" }

test "passing another by name" := describeAll [describer := plain] [Hearts, Spades] == "Hearts Spades"
```

For sorting, the simplest way is often a comparison function or a key:

<!-- snippet: interfaces.sw#custom-order -->
```stitchwort
def highestFirst (cards: List Card): List Card := cards.sortBy (a b => Ord.compare b.rank a.rank)

test "sort another way" := highestFirst [twoOfClubs, aceOfSpades] == [aceOfSpades, twoOfClubs]
test "sort by a key" := [aceOfSpades, twoOfClubs].sortOn .suit == [twoOfClubs, aceOfSpades]
```

## Replacing what's derived

A type's own instance replaces the derived one. `Show.fromText` builds a `Show` instance from one function:

<!-- snippet: interfaces.sw#custom-show -->
```stitchwort
type Celsius = { degrees: Int }

instance Celsius.instShow: Show Celsius := Show.fromText (temperature => "${temperature.degrees}°C")

def freezing: Celsius := { degrees = 0 }

test "custom text" := "${freezing}" == "0°C"
test "inside a list" := "${[freezing]}" == "[0°C]"
```

## Parameters the instance decides

An interface can have more type parameters after the first. The instance is still found by the first one, and the instance then says what the others are. A container interface uses this to say what a container holds:

<!-- snippet: interfaces.sw#determined -->
```stitchwort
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
```

Nothing in `(Contents.contents hand).map .suit` says the items are cards until the compiler finds `Hand.instContents`, which says so. Because the first parameter decides the rest, a type has one instance whatever the others are: a second `Contents Hand …` is an error, as it would be for a one-parameter interface. Its superclasses, if it has any, are about the first parameter ([below](#interfaces-that-need-other-interfaces)).

An instance can also leave a later parameter to an instance it asks for. A list of containers holds whatever its containers hold: `item` isn't in `List c`, but the instance found for `Contents c` says what it is:

<!-- snippet: interfaces.sw#determined-by-context -->
```stitchwort
instance Contents.instList [auto inner: Contents c item]: Contents (List c) item :=
  { contents = containers => containers.flatMap Contents.contents }

test "a list of hands holds cards" := howMany [hand, hand] == 4
```

A parameter fixed this way is never searched for, so the instance can't ask for an interface of `item` itself; and a parameter nothing fixes is an error, since nothing could choose it.

## Interfaces over containers

An interface's parameter can also be a type constructor, such as `Option` or `List`, which isn't a type until it's given one. `Functor`-style interfaces, about what a container does whatever it holds, are written this way:

<!-- snippet: interfaces.sw#type-constructor -->
```stitchwort
interface Container (f: Type → Type) = {
  map: [a b: Type] → f a → (a → b) → f b,
  mapId: ∀ [a: Type] (x: f a) => map x (y => y) = x
}

instance optionContainer: Container Option := { map = Option.map, mapId = match | None | Some _ => byComputing }

instance resultContainer: Container (a => Result a e) :=
  { map = Result.map, mapId = match | Ok _ | Err _ => byComputing }

def addOne [f: Type → Type] [auto container: Container f] (x: f Nat): f Nat := Container.map x (n => n + 1)

test "the same code on two containers" := addOne (Some 1) == Some 2 ∧ addOne (Ok 1: Result Nat Text) == Ok 2
```

An instance names the type with one argument left open. When the type has one argument its name is enough, `Container Option`; otherwise a lambda says which argument is open, `Container (a => Result a e)`, here the value rather than the error. Instances are found by the type's name, so `Result` has one `Container`. Its fields are polymorphic, which puts the interface in `Type 1`.

A call doesn't name the container: it's worked out from the argument. An `Option Nat` passed as an `f Nat` makes `f` `Option`, and a `Result Nat Text` makes it `a => Result a Text`, because the instance for `Result` says its value is the open argument; a rule such as "the last argument is the open one" would pick the error instead. If the type has no instance of the interface, or two interfaces the call asks for leave different arguments open, nothing is guessed: it's a type mismatch saying so, and you name the container yourself, `addOne [f := Option] x`.

The library has two of these, `Functor` (`map`, with the laws `mapId` and `mapMap`) and `Monad` (`pure`, `flatMap`, `Functor` as its parent and the laws `pureFlatMap`, `flatMapPure`, `flatMapAssoc` and `mapIsFlatMap`), with instances for `Option`, `Result` (over its value) and `List`; each instance's fields are the type's own functions, `Option.map`, `List.flatMap` and so on. A type of your own is an instance by proving the same laws, or shorter with `Monad.fromFlatMap pure flatMap pureFlatMap flatMapPure flatMapAssoc`, which builds the `Functor` too. Generic code over any monad is in the library: `Monad.join`, `List.traverse` and `List.sequence`, and the lemmas `Monad.joinPure`, `Monad.mapId`, `Monad.mapMap`, `Monad.flatMapMap` and `List.traversePure`.

A type with a `Monad` instance can be read with `let x <- e` ([chapter 4](04-functions.md#steps-that-may-find-nothing-let-x---e)), as an `Option` is. For a record `Logged a = { value: a, log: List Text }` whose instance's `flatMap` is `Logged.flatMap`, a block of `let a <- note "read x" x` lines is `Logged.flatMap (note "read x" x) (a => …)`, and goals show that call. Write the instance's `flatMap` as a named function rather than a lambda: the arrow calls it by name, so if its callback may perform an ability, `(k: a → {e} Logged b): {e} Logged b`, the lines after the arrow may perform what the function may. With a lambda field, or in code generic over the monad, the arrow goes through `Monad.flatMap`, whose callback is pure (`examples/accept/let-arrow-monad.sw`).

## Interfaces with laws

An interface can include **laws**: fields whose types are statements, which every instance must prove. The library's `Add` (what `+` and `List.sum` use) says that adding is associative and commutative, with `zero` as its unit:

<!-- snippet: ../../../crates/elab/src/std/core/AddMul.sw@Add -->
```stitchwort
interface Add (a: Type) = {
  zero: a,
  add: a → a → a,
  zeroAdd: ∀ (x: a) => add zero x = x,
  assoc: ∀ (x y z: a) => add (add x y) z = add x (add y z),
  comm: ∀ (x y: a) => add x y = add y x
}
```

So an instance for a type of your own needs a proof of each law. For a record of two numbers, each law follows from the same law for `Int`, field by field (`Vector.ext` says two `Vector`s are equal when their fields are; [chapter 10](10-proofs.md) explains proofs):

<!-- snippet: interfaces.sw#add -->
```stitchwort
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
```

Laws are erased: they cost nothing at run time. In exchange, a theorem about `List.sum` holds for every type with an `Add` instance.

`-` works the same way, through `Sub`. A `Sub` instance is built on the type's `Add` instance (its `add` field) and has one law of its own, `addSub`: taking away what you added gets you back, `(x + y) - y = x`. That holds for `Nat`, where `-` stops at zero, as well as for `Int`, so one interface covers both, and generic code can subtract on either:

<!-- snippet: interfaces.sw#sub -->
```stitchwort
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
```

A type whose subtraction would break the law (a counter that stops at a maximum, say) can't have `-`; it keeps a named function.

A minus sign in front, `-x`, goes through a third interface, `Neg`, built on `Sub` in the same way. Its law is `addNeg`: a value plus its negative is zero, `x + (-x) = 0`. `Int` has an instance; `Nat` has none, because it has no negatives, so `-n` on a `Nat` is an error.

<!-- snippet: interfaces.sw#neg -->
```stitchwort
instance Vector.instNeg: Neg Vector := {
  sub = Vector.instSub,
  neg = v => { dx = -v.dx, dy = -v.dy },
  addNeg = v =>
    Vector.ext { dx = v.dx + -v.dx, dy = v.dy + -v.dy } { dx = 0, dy = 0 } (Int.addNeg v.dx) (Int.addNeg v.dy)
}

test "minus in front uses Neg" := -to == { dx = -4, dy = 2 } ∧ from + -to == from - to

def bounce [auto neg: Neg a] (start step: a): a := start + step + -step

test "bounce" := bounce from to == from ∧ bounce (2: Int) 5 == 2
```

`/` and `%` are for numbers only.

`∪` and `∩`, a union and an intersection, go through `Union` and `Intersect`. Their laws say that the order and grouping don't matter, that joining a thing with itself changes nothing, and that each operation undoes what the other adds: `a ∪ (a ∩ b)` and `a ∩ (a ∪ b)` are both `a`. `Set` has instances, so on sets `a ∪ b` is just `Set.union a b`. A type of your own gets the operator with an instance, here proved from `Set`'s laws (`Eq.cong Palette.of` turns an equation between sets into one between palettes):

<!-- snippet: interfaces.sw#union -->
```stitchwort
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
```

`Map` has no instance: `Map.union` keeps the first map's value where both maps have a key, so the order would matter, and `m1 ∪ m2` is an error that says so. Lists have none either, since `xs ++ ys` and `ys ++ xs` are different lists. The symbols have no ASCII spelling: in ASCII, call the function, `a.union b`.

## Interfaces that need other interfaces

A vector space has two types, the vectors and the numbers that scale them, and its laws need both to have arithmetic: the numbers must be a field, and the vectors must add. The library's `VectorSpace` says so in two ways. Adding vectors is a superclass, `neg: Neg d`, as `Sub` has `Add`; a superclass is always about the first parameter, the one instances are found by. The field is an `auto` parameter of the interface itself, written after the type parameters as a type's `auto` parameter is, and the laws can use it:

<!-- snippet: ../../../crates/elab/src/std/Ring/VectorSpace.sw@VectorSpace -->
```stitchwort
interface VectorSpace (d k: Type) [auto field: Field k] = {
  neg: Neg d,
  scale: k → d → d,
  scaleOne: ∀ (x: d) => scale Mul.one x = x,
  scaleMul: ∀ (p q: k) (x: d) => scale (Mul.mul p q) x = scale p (scale q x),
  scaleAdd: ∀ (p: k) (x y: d) => scale p (Add.add x y) = Add.add (scale p x) (scale p y),
  addScale: ∀ (p q: k) (x: d) => scale (Add.add p q) x = Add.add (scale p x) (scale q x)
}
```

Generic code asks for the field first and then the space over it. Writing `VectorSpace d k` finds its field the way `[auto …]` finds anything, here the `field` just asked for; leave that out and the error says to add it:

<!-- snippet: interfaces.sw#vector-space -->
```stitchwort
def double [auto field: Field k] [auto space: VectorSpace d k] (x: d): d := VectorSpace.scale (Mul.one + Mul.one) x

test "a rational number is a vector over the rationals" := double (Rat.fraction 1 3) == Rat.fraction 2 3
```

Why a parameter and not a superclass like `neg`? Two spaces written after the same `[auto field: Field k]` share that one field, so a law about both (a pair of vectors scales as each half does) can be proved. With the field inside each space, each would have its own, and nothing would say they agree. Every field is a vector space over itself, `VectorSpace.ofField`, and `Rat` has an instance made from it. `Mod p` is a field only when `p` is prime, which an instance can't ask for, so `Mod.field prime` (with `prime: Nat.Prime p`) is passed by name: `[field := Mod.field prime]`.

A record that is a pair under another name needs none of this written again. An `Iso a b` is a way across and a way back that lose nothing (`Iso.refl`, `Iso.flipped` and `Iso.then` make more of them), and `Add.transport`, `Sub.transport`, `Neg.transport` and `VectorSpace.transport` build an instance on `a` from one on `b`, laws included. Every record whose fields are all data comes with one, generated: `T.iso`, from the record to the tuple of its fields, nested to the right (`(A, B, C)` is `(A, (B, C))`), or to the field's own type when there is only one. Here `Point` is `(Rat, Rat)` renamed, so `Point.iso: Iso Point (Rat, Rat)` is there without being written. And a vector space contains its `Neg`, which contains a `Sub`, which contains an `Add`: when `Point` has no instance of those of its own, the vector space instance supplies them, so its one line gives `+`, `-` and `-p` too:

<!-- snippet: interfaces.sw#transport -->
```stitchwort
type Point = { x: Rat, y: Rat }

instance Point.instVectorSpace: VectorSpace Point Rat := VectorSpace.transport Point.iso

test "a point adds, subtracts and scales as the pair does" :=
  let p: Point := { x = 1, y = 3 }
  p + p == { x = 2, y = 6 } ∧ p - p == Add.zero ∧ -p == { x = -1, y = -3 } ∧ VectorSpace.scale 2 p == { x = 2, y = 6 }
```

An instance supplies only the parents its type has no instance of. One declared on its own (say an `Add Point` that adds differently) is the type's instance, and the vector space must agree with it, or it is an error; two instances that would supply the same parent are an error too, naming both, so declare that parent once. Messages name a supplied instance by where it comes from, `Point.instVectorSpace.neg`.

A record with a proof field gets no `iso`, since the tuple would lose the proof, and nor does a type with several constructors. A record can also be like something other than its tuple: a `def T.iso` of your own, in the record's module, takes the generated one's place.

The library's interfaces are `DecEq` (`==`), `Ord` (order), `Show` (text), `Add` (`+`), `Sub` (`-`), `Neg` (`-x`), `Mul` (`*`), `Union` (`∪`), `Intersect` (`∩`), `Finite` (every value), and the algebra interfaces `CommutativeRing`, `Field` and `VectorSpace`, and `Iso` with the `transport` functions. More: [syntax.md, Interfaces](../syntax.md#interfaces), and the design note [interfaces.md](../proposals/interfaces.md).
