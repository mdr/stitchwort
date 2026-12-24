-- An instance that converts a marked type through a method written with a
-- dot waits for the mark's instance, and so does the method: nothing in the
-- instance names the function that converts, or what it needs.
import Std (Json, Option, Result, SafeNat, Text)

interface Sent (a: Type) = { send: a → Text }

interface Read (a: Type) = { read: a → Option Barrel }

-- The instance above its method, and both above the type.
instance Crate.sent: Sent Crate := { send = crate => crate.asText }

def Crate.asText (crate: Crate): Text := Json.encodeText crate

-- Of a field's method.
instance Parcel.sent: Sent Parcel := { send = parcel => parcel.crate.asText }

type Parcel = { crate: Crate }

-- Reading back: only the method's result names the type.
type Wire = new Text

instance Wire.read: Read Wire := { read = wire => wire.asBarrel.toOption }

def Wire.asBarrel: Wire → Result Barrel Json.Error
  | Wire text => Json.decodeText text

@[json]
type Crate = { count: SafeNat }

@[json]
type Barrel = { litres: SafeNat }

-- Below the type too.
instance Barrel.sent: Sent Barrel := { send = barrel => barrel.asText }

def Barrel.asText (barrel: Barrel): Text := Json.encodeText barrel

test "an instance that converts by a method" := Crate.sent.send { count = 3 } == "{\"count\":3}"

test "by a field's method" := Parcel.sent.send { crate = { count = 3 } } == "{\"count\":3}"

test "reading back by a method" :=
  (Wire.read.read (Wire "{\"litres\":3}")).map (barrel => barrel.asText) == Some "{\"litres\":3}"

test "below the type" := Barrel.sent.send { litres = 4 } == "{\"litres\":4}"
