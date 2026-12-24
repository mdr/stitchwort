-- Approach 5 of database-approaches.md: the schema is a value that types
-- depend on. A row's type is computed from the schema, and the database's
-- state carries its constraints as facts, so every write must prove them
-- again.
--
--   $ stitchwort test dependent.sw
namespace Probe

import Std (Bool, DecEq, Eq, Exists, List, Nat, Option, Result, Text, byDecision)

-- Part 1: what would be the library

type Kind = | Whole | Words | Flag

--| One column, as a schema states it.
type ColumnFact = { name: Text, kind: Kind, nullable: Bool }

def Kind.Cell: Kind → Type
  | Whole => Nat
  | Words => Text
  | Flag => Bool

--| One of two types, chosen by a test that the compiler computes.
def Pick: Bool → Type → Type → Type
  | True, yes, _ => yes
  | False, _, no => no

def pick [yes no: Type]: (which: Bool) → yes → no → Pick which yes no
  | True, left, _ => left
  | False, _, right => right

--| What a program holds for this column: an `Option` just when it may be null.
def ColumnFact.Cell (column: ColumnFact): Type := Pick column.nullable (Option column.kind.Cell) column.kind.Cell

type End = | Done

--| A row of a table with these columns: its cells in order, ending in `Done`.
def RowOf: List ColumnFact → Type
  | [] => End
  | [column, ..rest] => (column.Cell, RowOf rest)

type NoSuchColumn = | Missing

--| The type of the first column called `name`.
def CellAt (name: Text): List ColumnFact → Type
  | [] => NoSuchColumn
  | [column, ..rest] => Pick (column.name == name) column.Cell (CellAt name rest)

--| The cell of the first column called `name`.
def getAt (name: Text): (schema: List ColumnFact) → RowOf schema → CellAt name schema
  | [], _ => Missing
  | [column, ..rest], row => pick (column.name == name) row.fst (getAt name rest row.snd)

def ColumnFact.orNull (column: ColumnFact): ColumnFact := { column | nullable = True }

--| A row with every cell null: the right side of a left join that found nothing.
def RowOf.nulls: (schema: List ColumnFact) → RowOf (schema.map ColumnFact.orNull)
  | [] => Done
  | [_, ..rest] => (None, RowOf.nulls rest)

--| A row as the right side of a left join: a column that couldn't be null now can.
@[noReceiver]
def RowOf.found: (schema: List ColumnFact) → RowOf schema → RowOf (schema.map ColumnFact.orNull)
  | [], _ => Done
  | [{ name = _, kind = _, nullable = True }, ..rest], row => (row.fst, RowOf.found rest row.snd)
  | [{ name = _, kind = _, nullable = False }, ..rest], row => (Some row.fst, RowOf.found rest row.snd)

@[noReceiver]
def RowOf.beside: (left right: List ColumnFact) → RowOf left → RowOf right → RowOf (left ++ right)
  | [], _, _, row => row
  | [_, ..rest], right, mine, theirs => (mine.fst, RowOf.beside rest right mine.snd theirs)

--| Every left row, with each right row that matches, or with nulls if none does.
def leftJoin (left right: List ColumnFact)
    (mine: List (RowOf left))
    (theirs: List (RowOf right)) (on: RowOf left → RowOf right → Bool):
    List (RowOf (left ++ right.map ColumnFact.orNull)) :=
  mine.flatMap (row =>
    match theirs.filter (on row) with
      | [] => [RowOf.beside left (right.map ColumnFact.orNull) row (RowOf.nulls right)]
      | matches => matches.map (other => RowOf.beside left (right.map ColumnFact.orNull) row (RowOf.found right other)))

type Clash =
  | Taken (constraint: Text)
  | StillUsed (constraint: Text)
  | NoSuchRow

-- Part 2: what the service's author writes

def Parcels.schema: List ColumnFact := [
  { name = "id", kind = Whole, nullable = False },
  { name = "tracking", kind = Words, nullable = False },
  { name = "owner", kind = Words, nullable = False },
  { name = "grams", kind = Whole, nullable = False },
  { name = "courier", kind = Whole, nullable = True },
  { name = "delivered", kind = Flag, nullable = False }
]

def Couriers.schema: List ColumnFact :=
  [{ name = "courierId", kind = Whole, nullable = False }, { name = "name", kind = Words, nullable = False }]

type Parcel = {
  id: Nat,
  tracking: Text,
  owner: Text,
  grams: Nat,
  courier: Option Nat,
  delivered: Bool
}
type Courier = { id: Nat, name: Text }
type EventKind = | Delivered
type Event = { parcel: Nat, kind: EventKind }

def Parcel.row (parcel: Parcel): RowOf Parcels.schema :=
  (parcel.id, (parcel.tracking, (parcel.owner, (parcel.grams, (parcel.courier, (parcel.delivered, Done))))))

def Courier.row (courier: Courier): RowOf Couriers.schema := (courier.id, (courier.name, Done))

--| The database's state, with its constraints as facts: a unique key, a
--| reference, and the service's own rule about delivery.
type Depot = {
  parcels: List Parcel,
  couriers: List Courier,
  events: List Event,
  next: Nat,
  codes: List.Distinct (parcels.map (p => p.tracking)),
  refs: ∀ (p ∈ parcels) => ∀ (c: Nat) => p.courier = Some c → c ∈ couriers.map (x => x.id),
  logged: ∀ (p ∈ parcels) => p.delivered = True → { parcel = p.id, kind = Delivered } ∈ events
}

--| Book a parcel. A tracking code already used is a clash, as a value.
def Depot.book (depot: Depot) (tracking owner: Text) (grams: Nat): Result Depot Clash :=
  if taken: tracking ∈ depot.parcels.map (p => p.tracking) then Err (Taken "parcels_tracking_key")
  else
    Ok { depot |
      parcels = [{ id = depot.next, tracking, owner, grams, courier = None, delivered = False }, ..depot.parcels],
      next = depot.next + 1,
      codes = Both taken depot.codes,
      refs = p member c has =>
        match member with
          | Inl same => (Option.noneNotSome c (rewrite <- same at has)).impossible
          | Inr old => depot.refs p old c has,
      logged = p member done =>
        match member with
          | Inl same => (Bool.falseNotTrue (rewrite <- same at done)).impossible
          | Inr old => depot.logged p old done
    }

def Parcel.mark (parcel: Parcel) (id: Nat): Parcel := { parcel | delivered = parcel.delivered || parcel.id == id }

theorem Parcel.markKeepsCodes ∀ (id: Nat) (parcels: List Parcel):
    (parcels.map (p => p.mark id)).map (p => p.tracking) = parcels.map (p => p.tracking) :=
  match parcels with
    | [] => byComputing
    | [first, ..rest] => Eq.cong (tail => [first.tracking, ..tail]) (Parcel.markKeepsCodes id rest)

--| Mark a parcel delivered and record the event: one new state or none.
def Depot.deliver (depot: Depot) (id: Nat): Result Depot Clash :=
  if depot.parcels.any (p => p.id == id) then
    Ok { depot |
      parcels = depot.parcels.map (p => p.mark id),
      events = [{ parcel = id, kind = Delivered }, ..depot.events],
      codes = rewrite Parcel.markKeepsCodes id depot.parcels then depot.codes,
      refs = p member c has =>
        Exists.elim (List.memMapElim (q => q.mark id) p depot.parcels member) (q both =>
          depot.refs q both.left c (rewrite <- both.right at has)),
      logged = p member done =>
        Exists.elim
          [goal := { parcel = p.id, kind = Delivered } ∈ [{ parcel = id, kind = Delivered }, ..depot.events]]
          (List.memMapElim (q => q.mark id) p depot.parcels member)
          (q both =>
            let marked: (q.delivered || q.id == id) = True := rewrite <- both.right at done
            match was: q.delivered with
              | True => rewrite <- both.right then Inr (depot.logged q both.left was)
              | False =>
                let same: q.id = id := DecEq.sound marked
                rewrite <- both.right then Inl (Eq.cong (n => ({ parcel = n, kind = Delivered }: Event)) same.flipped))
    }
  else Err NoSuchRow

--| Remove a courier, refused while a parcel points at it.
def Depot.removeCourier (depot: Depot) (courier: Nat): Result Depot Clash :=
  if used: Some courier ∈ depot.parcels.map (p => p.courier) then Err (StillUsed "parcels_courier_fkey")
  else
    Ok { depot |
      couriers = depot.couriers.filter (x => x.id != courier),
      refs = p member c has =>
        let other: c ≠ courier := same =>
          used (rewrite same at (rewrite has at List.memMap depot.parcels p member (q => q.courier)))
        Exists.elim (List.memMapElim (x => x.id) c depot.couriers (depot.refs p member c has)) (x both =>
          let kept: x ∈ depot.couriers.filter (y => y.id != courier) :=
            List.memFilterIntro depot.couriers
              (y => y.id != courier)
              both.left
              (DecEq.trueOfNe (rewrite both.right then other))
          rewrite <- both.right then List.memMap (depot.couriers.filter (y => y.id != courier)) x kept (y => y.id))
    }

--| No two parcels share a tracking code, in any state there can be.
theorem Depot.noSharedCode ∀ (depot: Depot): List.Distinct (depot.parcels.map (p => p.tracking)) := depot.codes

--| No parcel points at a courier that isn't there, in any state there can
--| be: so none points at a courier that was removed.
theorem Depot.noDangling ∀ (depot: Depot) (p: Parcel)
    (member: p ∈ depot.parcels) (c: Nat)
    (points: p.courier = Some c):
    c ∈ depot.couriers.map (x => x.id) :=
  depot.refs p member c points

--| Every delivered parcel has its event, in any state there can be.
theorem Depot.deliveredIsLogged ∀ (depot: Depot) (p: Parcel)
    (member: p ∈ depot.parcels)
    (done: p.delivered = True):
    { parcel = p.id, kind = Delivered } ∈ depot.events :=
  depot.logged p member done

def start: Depot := {
  parcels = [
    { id = 1, tracking = "SW1", owner = "ada", grams = 1200, courier = Some 7, delivered = False },
    { id = 2, tracking = "SW2", owner = "ada", grams = 20, courier = None, delivered = False },
    { id = 3, tracking = "SW3", owner = "bob", grams = 500, courier = Some 7, delivered = False }
  ],
  couriers = [{ id = 7, name = "Swift" }, { id = 8, name = "Hare" }],
  events = [],
  next = 4,
  codes = byDecision,
  refs = p member c has =>
    match member with
      | Inl same => Inl (Option.someInjective (rewrite <- same at has))
      | Inr (Inl same) => (Option.noneNotSome c (rewrite <- same at has)).impossible
      | Inr (Inr (Inl same)) => Inl (Option.someInjective (rewrite <- same at has))
      | Inr (Inr (Inr none)) => none.impossible,
  logged = p member done =>
    match member with
      | Inl same => (Bool.falseNotTrue (rewrite <- same at done)).impossible
      | Inr (Inl same) => (Bool.falseNotTrue (rewrite <- same at done)).impossible
      | Inr (Inr (Inl same)) => (Bool.falseNotTrue (rewrite <- same at done)).impossible
      | Inr (Inr (Inr none)) => none.impossible
}

-- The seven tasks

def Depot.parcel (depot: Depot) (id: Nat): Option (RowOf Parcels.schema) :=
  (depot.parcels.find (p => p.id == id)).map Parcel.row

def Depot.heavyOf (depot: Depot) (owner: Text) (atLeast: Nat): List Parcel :=
  depot.parcels.filter (p => p.owner == owner && p.grams >= atLeast) |> .sortOn .grams

def Depot.carried (depot: Depot): List (Text, Text) :=
  [for p in depot.parcels, c in depot.couriers.filter (c => p.courier == Some c.id) => (p.tracking, c.name)]

def Depot.withCourier (depot: Depot): List (RowOf (Parcels.schema ++ Couriers.schema.map ColumnFact.orNull)) :=
  leftJoin Parcels.schema Couriers.schema
    (depot.parcels.map Parcel.row)
    (depot.couriers.map Courier.row)
    (parcel courier => getAt "courier" Parcels.schema parcel == Some (getAt "courierId" Couriers.schema courier))

def Depot.gramsByOwner (depot: Depot): List (Text, Nat) := (depot.parcels.map .owner).uniqueDecEq.map (owner =>
  (owner, (depot.parcels.filter (p => p.owner == owner)).sumBy .grams))

test "1: a parcel by id, its cells typed by the schema" :=
  (start.parcel 1).map (row => (getAt "grams" Parcels.schema row, getAt "courier" Parcels.schema row))
    == Some (1200, Some 7)

test "2: ada's parcels of at least 100 grams, lightest first" := (start.heavyOf "ada" 100).map .tracking == ["SW1"]

test "3: inner join" := start.carried == [("SW1", "Swift"), ("SW3", "Swift")]

test "4: left join, the courier's name an Option by the computed type" :=
  let names: List (Text, Option Text) := start.withCourier.map (row =>
    (
      getAt "tracking" (Parcels.schema ++ Couriers.schema.map ColumnFact.orNull) row,
      getAt "name" (Parcels.schema ++ Couriers.schema.map ColumnFact.orNull) row
    ))
  names == [("SW1", Some "Swift"), ("SW2", None), ("SW3", Some "Swift")]

test "5: total grams per owner" := start.gramsByOwner == [("ada", 1220), ("bob", 500)]

test "6: booking a code already used is a clash, a new one is saved" :=
  ((start.book "SW1" "cy" 10).map .parcels.length == Err (Taken "parcels_tracking_key"))
    && ((start.book "SW9" "cy" 10).map .parcels.length == Ok 4)

test "7: delivered and its event, or neither" :=
  ((start.deliver 2).map (d => (d.parcels.filter .delivered |> .map .id, d.events.length)) == Ok ([2], 1))
    && ((start.deliver 99).map .events.length == Err NoSuchRow)

test "a courier with parcels can't be removed, one without can" :=
  ((start.removeCourier 7).map .couriers.length == Err (StillUsed "parcels_courier_fkey"))
    && ((start.removeCourier 8).map .couriers.length == Ok 1)
