-- expect-error: E-REFL
-- A false security property of a small service, whose proof fails: the
-- search runs the service under its handlers and shows who saw whose
-- parcel. The hypothesis says what the service answered, `= Ok parcel`,
-- so `parcel` is taken from the answer rather than made and compared.
-- Parcels can be compared, but hardly any parcel made would be the one
-- answered with, and one that was would come from a larger world than
-- the statement needs (SW-7718, SW-7915).
import Std (Empty, List, Nat, Option, Result, State, Text)

type UserId = new Text

--| A weight a courier will take: over nothing, and at most 30 kg.
type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

type Parcel = { owner: UserId, weight: Weight }

type World = { parcels: List Parcel }

ability Parcels where
  find: Nat → {Parcels} Option Parcel

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

type ParcelError = | NoSuchParcel (id: Nat)

-- The bug: nothing checks that the parcel is the user's.
def showParcel (user: UserId) (id: Nat): {Parcels, Throw ParcelError} Parcel :=
  let Some parcel := Parcels.find id else throw (NoSuchParcel id)
  parcel

def parcelsInMemory (prog: () → {Parcels, State World | e} a): {State World | e} a :=
  handle prog() with
    | return result => result
    | Parcels.find id, resume => resume ((State.get ()).parcels.get id)

def shownTo (world: World) (user: UserId) (id: Nat): Result Parcel ParcelError :=
  State.run world (() =>
    parcelsInMemory (() =>
      handle showParcel user id with
        | return parcel => Ok parcel
        | Throw.raise error, _ => Err error))
    |> .snd

theorem showsOnlyYourOwn ∀ (world: World) (user: UserId) (id: Nat) (parcel: Parcel)
    (shown: shownTo world user id = Ok parcel):
    parcel.owner = user :=
  byComputing
