-- The matches of `examples/reject/record-case-missing-shapes.sw`, each with
-- the arms its missing-case message suggested pasted in after its own, in
-- the order given (their `?` bodies made 9): every one parses, the match is
-- then complete, and none is redundant.
import Std (Byte)

type Lamp = | Lit | Dark | Broken

type Crate = { kind: Nat, weight: Nat }

type Parcel = { tag: Byte, mark: Char, count: Nat, fragile: Bool, lamp: Lamp }

type Shelf = { front: Crate, depth: Nat }

type Slot = { only: Nat }

type Duo (a b: Type) = { left: a, right: b }

type Cargo = | Loaded (crate: Crate) (extra: Nat) | Empty

def alone: Crate → Nat
  | { kind = 1, .. } => 0
  | { kind = 2, weight = 0 } => 1
  | x => 9

def aloneBool: Parcel → Nat
  | { fragile = True, .. } => 0
  | { fragile = False, .. } => 9

def aloneEnum: Parcel → Nat
  | { lamp = Lit, .. } => 0
  | { lamp = Dark, fragile = True, .. } => 1
  | { fragile = False, lamp = Dark, .. } => 9
  | { lamp = Broken, .. } => 9

def inList: List Crate → Nat
  | [] => 0
  | [{ kind = 1, .. }, .._] => 1
  | [x, ..xs] => 9

def inPair: Pair Crate Bool → Nat
  | ({ kind = 1, .. }, _) => 0
  | (_, True) => 1
  | (x, False) => 9

def inSome: Option Crate → Nat
  | Some { kind = 1, .. } => 0
  | None => 1
  | Some value => 9

def inSomeBool: Option Parcel → Nat
  | Some { fragile = True, .. } => 0
  | None => 1
  | Some ({ fragile = False, .. }) => 9

def inCtor: Cargo → Nat
  | Loaded ({ kind = 1, .. }) _ => 0
  | Loaded _ 0 => 1
  | Empty => 2
  | Loaded crate extra => 9

def inCtorBool: Pair Parcel Cargo → Nat
  | ({ fragile = True, .. }, Loaded _ _) => 0
  | (_, Empty) => 1
  | ({ fragile = False, .. }, Loaded crate extra) => 9

def twoColumns: Parcel → Parcel → Nat
  | { fragile = True, .. }, { lamp = Lit, .. } => 0
  | { fragile = False, .. }, { fragile = False, .. } => 1
  | { fragile = False, .. }, { fragile = True, .. } => 9
  | { fragile = True, .. }, { lamp = Dark, .. } => 9
  | { fragile = True, .. }, { lamp = Broken, .. } => 9

def byteField: Parcel → Nat
  | { tag = 10, .. } => 0
  | { tag = 13, fragile = True, .. } => 1
  | { tag = 13, fragile = False, .. } => 9
  | x => 9

def charField: Parcel → Nat
  | { mark = 'a', .. } => 0
  | { mark = 'b', fragile = True, .. } => 1
  | { mark = 'b', fragile = False, .. } => 9
  | x => 9

def natField: Parcel → Nat
  | { count = 0, .. } => 0
  | { count = 1, lamp = Lit, .. } => 1
  | { count = 1, lamp = Dark, .. } => 9
  | { count = 1, lamp = Broken, .. } => 9
  | x => 9

def nested: Shelf → Nat
  | { front = { kind = 1, .. }, .. } => 0
  | { front = { kind = 2, weight = 0 }, depth = 0 } => 1
  | x => 9

def nestedBool: Pair Shelf Bool → Nat
  | ({ depth = 0, .. }, True) => 0
  | ({ front = { kind = 0, .. }, .. }, False) => 1
  | ({ depth = 0, .. }, False) => 9
  | ({ front = { kind = 0, .. }, .. }, True) => 9
  | (x, y) => 9

def single: Slot → Nat
  | { only = 3 } => 0
  | x => 9

def singleIn: List Slot → Nat
  | [{ only = 3 }] => 0
  | [] => 1
  | [{ only = 3 }, x, ..xs] => 9
  | [x, ..xs] => 9

def generic: Duo Bool Lamp → Nat
  | { left = True, right = Lit } => 0
  | { left = False, .. } => 1
  | { left = True, right = Dark } => 9
  | { left = True, right = Broken } => 9

def genericNat: Duo Nat (Option Bool) → Nat
  | { left = 0, right = Some True } => 0
  | { left = 0, right = None } => 1
  | { left = 0, right = Some False } => 9
  | x => 9

def twoGaps: Pair Byte Bool → Nat
  | ({ value = Succ Zero, .. }, _) => 1
  | ({ value = Zero, .. }, True) => 2
  | ({ value = Succ (Succ (Succ _)), .. }, False) => 3
  | (0, False) => 9
  | (2, x) => 9
  | ({ value = Succ (Succ (Succ n)), .. }, True) => 9

def byteInField: Parcel → Nat
  | { tag = { value = Succ (Succ _), .. }, .. } => 0
  | { tag = 0, fragile = True, .. } => 1
  | { tag = 0, fragile = False, .. } => 9
  | { tag = 1, .. } => 9
