-- expect-error: E-NONEXHAUSTIVE
-- A missing case of a record is the record pattern that names the fields the
-- arms looked at, `{ kind = 2, .. }`, or `_` when none matters: alone, in a
-- list, a pair, an option, a constructor argument, nested, and with a byte,
-- a character, a number, a `Bool` and an enum in its fields. Each suggested
-- arm can be pasted in: `examples/accept/record-case-arms-pasted.sw` has them.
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

def aloneBool: Parcel → Nat
  | { fragile = True, .. } => 0

def aloneEnum: Parcel → Nat
  | { lamp = Lit, .. } => 0
  | { lamp = Dark, fragile = True, .. } => 1

def inList: List Crate → Nat
  | [] => 0
  | [{ kind = 1, .. }, .._] => 1

def inPair: Pair Crate Bool → Nat
  | ({ kind = 1, .. }, _) => 0
  | (_, True) => 1

def inSome: Option Crate → Nat
  | Some { kind = 1, .. } => 0
  | None => 1

def inSomeBool: Option Parcel → Nat
  | Some { fragile = True, .. } => 0
  | None => 1

def inCtor: Cargo → Nat
  | Loaded ({ kind = 1, .. }) _ => 0
  | Loaded _ 0 => 1
  | Empty => 2

def inCtorBool: Pair Parcel Cargo → Nat
  | ({ fragile = True, .. }, Loaded _ _) => 0
  | (_, Empty) => 1

def twoColumns: Parcel → Parcel → Nat
  | { fragile = True, .. }, { lamp = Lit, .. } => 0
  | { fragile = False, .. }, { fragile = False, .. } => 1

def byteField: Parcel → Nat
  | { tag = 10, .. } => 0
  | { tag = 13, fragile = True, .. } => 1

def charField: Parcel → Nat
  | { mark = 'a', .. } => 0
  | { mark = 'b', fragile = True, .. } => 1

def natField: Parcel → Nat
  | { count = 0, .. } => 0
  | { count = 1, lamp = Lit, .. } => 1

def nested: Shelf → Nat
  | { front = { kind = 1, .. }, .. } => 0
  | { front = { kind = 2, weight = 0 }, depth = 0 } => 1

def nestedBool: Pair Shelf Bool → Nat
  | ({ depth = 0, .. }, True) => 0
  | ({ front = { kind = 0, .. }, .. }, False) => 1

def single: Slot → Nat
  | { only = 3 } => 0

def singleIn: List Slot → Nat
  | [{ only = 3 }] => 0
  | [] => 1

def generic: Duo Bool Lamp → Nat
  | { left = True, right = Lit } => 0
  | { left = False, .. } => 1

def genericNat: Duo Nat (Option Bool) → Nat
  | { left = 0, right = Some True } => 0
  | { left = 0, right = None } => 1

def twoGaps: Pair Byte Bool → Nat
  | ({ value = Succ Zero, .. }, _) => 1
  | ({ value = Zero, .. }, True) => 2
  | ({ value = Succ (Succ (Succ _)), .. }, False) => 3

def byteInField: Parcel → Nat
  | { tag = { value = Succ (Succ _), .. }, .. } => 0
  | { tag = 0, fragile = True, .. } => 1
