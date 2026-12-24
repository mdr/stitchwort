-- What converts a marked type waits for the mark's instance, wherever it is
-- written: an instance of another interface that converts through a
-- function, directly or by a helper, and a codec by hand that reads through
-- a marked type. Nothing but the functions used says that they need one.
import Std (Json, SafeNat, Text)

interface Sent (a: Type) = { send: a → Text }

instance Crate.sent: Sent Crate := { send = Json.encodeText }

instance Barrel.sent: Sent Barrel := { send = Barrel.line }

def Barrel.line (barrel: Barrel): Text := Json.encodeText barrel

-- Of a field, whose type the instance doesn't name.
instance Parcel.sent: Sent Parcel := { send = parcel => Json.encodeText parcel.crate }

type Parcel = { crate: Crate }

-- Of types whose names constructors have too: another type's, and its own.
instance Circle.sent: Sent Circle := { send = Json.encodeText }

instance Grams.sent: Sent Grams := { send = Json.encodeText }

type Shape = | Circle (circle: Circle) | Point

@[json]
type Circle = { radius: SafeNat }

@[json]
type Grams = new SafeNat

type Hand = { m: SafeNat }

instance Hand.codec: Json.Codec Hand :=
  let raw: Std.Described Raw := Json.Codec.described
  {
    described = { raw |
      toData = (hand: Hand) => raw.toData { n = hand.m },
      fromData = data => (raw.fromData data).map (r => ({ m = r.n }: Hand))
    }
  }

@[json]
type Glove = { hand: Hand }

@[json]
type Raw = { n: SafeNat }

@[json]
type Crate = { count: SafeNat }

@[json]
type Barrel = { litres: SafeNat }

-- A type in another's namespace is not that type.
@[json]
type Order = { lines: List Order.Line }

@[json]
type Order.Line = { item: Text }

test "an instance that converts" := Crate.sent.send { count = 3 } == "{\"count\":3}"

test "through a helper" := Barrel.sent.send { litres = 3 } == "{\"litres\":3}"

test "of a field" := Parcel.sent.send { crate = { count = 3 } } == "{\"count\":3}"

test "of a type a constructor is named as" := Circle.sent.send { radius = 3 } == "{\"radius\":3}"

test "of a new type" := Grams.sent.send (Grams 3) == "3"

test "a codec by hand above" := Json.encodeText ({ hand = { m = 1 } }: Glove) == "{\"hand\":{\"n\":1}}"

test "a type in the type's namespace" :=
  Json.encodeText ({ lines = [{ item = "a" }] }: Order) == "{\"lines\":[{\"item\":\"a\"}]}"
