-- A constructor may have the name of a type: of its own, of the type it
-- holds, or of any other. Where a type is written the name means the type,
-- and the instances written for a type (`==`, order, `Show`, sets, `@[json]`)
-- work as for any other names.
import Std (Json, Option, Result, SafeNat, Set)

type Circle = { radius: Std.Nat }

type Square = { side: Std.Nat }

type Shape = | Circle (circle: Circle) | Square (square: Square)

def round: Shape := Shape.Circle { radius = 1 }

def flat: Shape := Shape.Square { side = 2 }

def Circle.double (c: Circle): Circle := { radius = 2 * c.radius }

test "eq" := round == Shape.Circle { radius = 1 } && round != flat

test "order" := round < flat

test "a record's order" := ({ radius = 1 }: Circle) < ({ radius = 2 }: Circle)

test "show" := Show.toSource round == "Circle { radius = 1 }"

test "set" := (Set.fromList [round, flat, round]).size == 2

test "a method" := Circle.double { radius = 1 } == ({ radius = 2 }: Circle)

-- Its own name, and another type's, with parameters.
type Box (a: Type) = | Box (inner: a) | Pair (pair: Pair a)

type Pair (a: Type) = { first: a, second: a }

def paired: Box Std.Nat := Box.Pair { first = 1, second = 2 }

test "with a parameter" := paired == Box.Pair { first = 1, second = 2 } && Box.Box 3 < paired

test "with a parameter, shown" := Show.toSource (Box.Box 3: Box Std.Nat) == "Box 3"

test "a parameterised record" := ({ first = 1, second = 2 }: Pair Std.Nat) < ({ first = 1, second = 3 }: Pair Std.Nat)

-- Constructors named as library types, holding them. A file with such a
-- constructor writes the library type in full, as `Std.Nat`.
type Value =
  | Text (text: Std.Text)
  | Nat (nat: Std.Nat)
  | Bool (bool: Std.Bool)
  | List (list: Std.List Std.Nat)

test "library names" :=
  Value.Text "a" == Value.Text "a" && Value.Nat 1 != Value.Bool True && Value.Text "a" < Value.List [1]

test "library names, shown" := Show.toSource (Value.List [1, 2]) == "List [1, 2]"

-- A record type named by a constructor of a later type, with proofs.
type Small = { n: Std.Nat, fits: n < 10 }

type Held = | Small (small: Small) | Empty

test "a record with a proof" := Held.Small { n = 1, fits = byComputing } != Held.Empty

-- `@[json]`, where the record and the union's constructor share a name.
@[json]
type Parcel = { grams: SafeNat }

@[json]
type Item = | Parcel (parcel: Parcel) | Letter

test "json" := Json.encodeText (Item.Parcel { grams = 5 }) == "{\"tag\":\"Parcel\",\"parcel\":{\"grams\":5}}"
