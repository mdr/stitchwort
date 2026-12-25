-- expect-error: E-MARK-FIELD
-- A type whose constructors have no fields can be a word in JSON, a key and a
-- column, each from a `Spelling`: the error shows the lines to write, and only
-- the last where the words are there already.
import Std (Json, Map, Nat, Option, SafeNat, Spelling, Sql, Text)

type Role = | Owner | InProgress

type Light = | Red | Green

def Light.spelling: Spelling Light :=
  Spelling.of (match
    | Red => "red"
    | Green => "green")

type Load = { grams: Nat }

@[json]
type Invitation = { name: Text, role: Role }

@[json]
type Seats = { most: Map Role SafeNat, light: Light }

@[sql]
type Member = { id: Nat, role: Role }

@[sql]
type Guest = { id: Nat, role: Option Role }

-- No word for a type that holds something.
@[sql]
type Parcel = { id: Nat, load: Load }
