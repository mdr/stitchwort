-- expect-error: E-REFL
-- A true property of a small service, with a proof that fails: the search
-- runs the service under its handlers, finds no case that breaks it, and
-- says nothing. Nor for `foundIsAsked`, about a lookup run under no
-- handler: its run stops at the operation, which is no answer `Some
-- parcel`, so no input makes the hypothesis hold (SW-7718).
import Std (Empty, List, Nat, Option, Result, State, Text)

type UserId = new Text

type Weight = { grams: Nat, ok: 0 < grams ∧ grams ≤ 30000 }

type Parcel = { owner: UserId, weight: Weight }

type World = { parcels: List Parcel }

ability Parcels where
  find: Nat → {Parcels} Option Parcel

ability Throw (e: Type) where
  raise: e → {Throw e} Empty

def throw (error: e): {Throw e} a := Empty.absurd (Throw.raise error)

type ParcelError =
  | NoSuchParcel (id: Nat)

def showParcel (user: UserId) (id: Nat): {Parcels, Throw ParcelError} Parcel :=
  let Some parcel := Parcels.find id else throw (NoSuchParcel id)
  if parcel.owner == user then parcel else throw (NoSuchParcel id)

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

def looked (id: Nat): {Parcels} Option Parcel := Parcels.find id

theorem foundIsAsked ∀ (id: Nat) (user: UserId) (parcel: Parcel) (found: looked id = Some parcel):
    parcel.owner = user :=
  byComputing
