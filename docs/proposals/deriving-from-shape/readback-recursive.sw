-- The read-back proofs (readback.sw) for the harder types: proofs between
-- fields, a type that holds itself (its codec a copy of what the mark
-- generates, whose names a file cannot write), and a held codec with no law.

import Std (Bool, Decidable, Eq, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Described.Data (DCase, DList, DText)
import Std.Described.Shape (SList, SOption, SRecord, SRef, SText)

-- a proof between two fields that aren't computed
@[json]
type Middle = {
  low: SafeNat,
  ok: 0 < low.value,
  high: SafeNat,
  more: low.value ≤ high.value
}

theorem Middle.faithful: Json.IsFaithful Middle := {
  whole = byComputing,
  fits = (scope =>
    match
      | { low, ok, high, more } => rewrite Json.faithfulSafeNat.fits scope low, Json.faithfulSafeNat.fits scope high),
  back = (match
    | { low, ok, high, more } =>
      rewrite Json.faithfulSafeNat.back low then
        Decidable.elimEq _ _ _ _
          (_ =>
            rewrite Json.faithfulSafeNat.back high then
              Decidable.elimEq _ _ _ _ (_ => byComputing) (over => (over more).impossible))
          (over => (over ok).impossible))
}

-- a type that holds itself: the codec as the mark writes it, under names
type Folder = { name: Text, inside: List Folder, spare: Option Folder }

def Folder.toData: Folder → Std.Described.Data
  | { name, inside, spare } => DCase 0 [DText name, DList (Folder.items inside), Folder.to2 spare]

def Folder.to2: Option Folder → Std.Described.Data
  | None => DCase 0 []
  | Some x => DCase 1 [Folder.toData x]

def Folder.items: List Folder → List Std.Described.Data
  | [] => []
  | [x, ..xs] => [Folder.toData x, ..Folder.items xs]

def Folder.fromData: Std.Described.Data → Result Folder Std.Described.Refusal
  | DCase 0 [d0, d1, d2] =>
    let c0: Std.Described Text := Json.Codec.described
    (Std.Described.inField "name" (c0.fromData d0)).flatMap (name =>
      (Std.Described.inField "inside" (Folder.from1 d1)).flatMap (inside =>
        (Std.Described.inField "spare" (Folder.from2 d2)).flatMap (spare => Ok { name, inside, spare })))
  | _ => Std.Described.notA "Folder"

def Folder.read1: Nat → List Std.Described.Data → Result (List Folder) Std.Described.Refusal
  | _, [] => Ok []
  | i, [x, ..xs] => Std.Described.consItem i (Folder.fromData x) (Folder.read1 (i + 1) xs)

def Folder.from1: Std.Described.Data → Result (List Folder) Std.Described.Refusal
  | DList xs => Folder.read1 0 xs
  | _ => Std.Described.notA "List"

def Folder.from2: Std.Described.Data → Result (Option Folder) Std.Described.Refusal
  | DCase 0 [] => Ok None
  | DCase 1 [x] => (Folder.fromData x).map Some
  | _ => Std.Described.notA "Option"

def Folder.shape: Std.Described.Shape := SRecord "Folder" [
  { name = "name", shape = SText },
  { name = "inside", shape = SList (SRef "Folder") },
  { name = "spare", shape = SOption (SRef "Folder") }
]

instance Folder.json: Json.Codec Folder :=
  { described = { shape = Folder.shape, toData = Folder.toData, fromData = Folder.fromData } }

theorem Folder.fits ∀ (scope: Std.Described.Scope) (x: Folder): Json.fits scope Folder.shape (Folder.toData x) :=
  match x with
    | { name, inside, spare = None } => rewrite Folder.fitsItems (scope.inside Folder.shape) inside
    | { name, inside, spare = Some x } =>
      rewrite Folder.fitsItems (scope.inside Folder.shape) inside, Folder.fits (scope.inside Folder.shape) x

theorem Folder.fitsItems ∀ (scope: Std.Described.Scope) (xs: List Folder):
    Json.fitsItems scope Folder.shape (Folder.items xs) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite Folder.fits scope x, Folder.fitsItems scope rest

theorem Folder.back ∀ (x: Folder): Folder.fromData (Folder.toData x) = Ok x := match x with
  | { name, inside, spare = None } => rewrite Folder.backItems 0 inside
  | { name, inside, spare = Some x } => rewrite Folder.backItems 0 inside, Folder.back x

theorem Folder.backItems ∀ (i: Nat) (xs: List Folder): Folder.read1 i (Folder.items xs) = Ok xs := match xs with
  | [] => byComputing
  | [x, ..rest] => rewrite Folder.back x, Folder.backItems (i + 1) rest

theorem Folder.faithful: Json.IsFaithful Folder := { whole = byComputing, fits = Folder.fits, back = Folder.back }

theorem Folder.textBack ∀ (x: Folder)
    (shallow: Json.depth (Json.encode x) ≤ Json.maxDepth):
    Json.decodeText (Json.encodeText x) = Ok x :=
  (Folder.faithful.asText byComputing).textReadBackShallow x byComputing shallow

-- a codec by hand with no law, held by a marked type
type Odd = { n: SafeNat }

instance Odd.json: Json.Codec Odd :=
  let raw: Std.Described SafeNat := Json.Codec.described
  {
    described = {
      shape = raw.shape,
      toData = (odd: Odd) => raw.toData 7,
      fromData = data => (raw.fromData data).map (n => ({ n }: Odd))
    }
  }

@[json]
type Holder = { odd: Odd }

test "the mark works without a proof" := Json.encodeText ({ odd = { n = 1 } }: Holder) == "{\"odd\":7}"
