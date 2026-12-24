-- What the `Sql` ability needs for an insert whose key the database
-- makes (`Std.Sql.Add`, SW-8004): one more operation, `add`, beside
-- `write`. A write answers `Result () Sql.Clash`, which has no room for
-- the number; an add answers `Result Nat Sql.Clash`. Here the ability is
-- written again as `Db`, with `ask` left out, so that the change can be
-- read and run without touching `Sql/Ability.sw`; `Sql.Way`, `Sql.Mark`
-- and `Sql.World` are the library's own.
--
-- In `Sql/Ability.sw` the change is the lines marked NEW: the operation,
-- its arm in `Sql.onModel` (the model's two ways make two numbers), its
-- arm in `Sql.recording`, `Sql.Add.save`, and the law `addOnModel`.
--
-- With it a parcel and its first event, both with made keys, are booked
-- in one transaction: two adds, the second using the first's number.

import Std (Bool, Eq, Fail, List, Nat, Result, Sql, Text, Throw)
import Std.Sql.Way (Kept, Reversed)
import Std.Sql.Mark (Begin, Commit, TakeBack)
import Std.Sql.Clash (Taken)

ability Db (db: Type) where
  write: Sql.Write db → {Db db} Result () Sql.Clash
  -- NEW: saves all of the add or none, and answers the number made.
  add: Sql.Add db → {Db db} Result Nat Sql.Clash
  mark: Sql.Mark → {Db db} ()

--| NEW. How far above the rows' numbers the model makes a new one:
--| a different number each way, so a test that names a number passes
--| one way and not the other.
def gapOf: (way: Sql.Way) → Nat
  | Kept => 0
  | Reversed => 1

--| NEW (`Sql.Add.save`). Saves the add, all of it or none, and answers
--| the number the database made.
def save (add: Sql.Add db): {Db db} Result Nat Sql.Clash := Db.add add

--| `Sql.transaction`, as it is.
def transaction (body: () → {Db db, Fail, Throw r} a): {Db db, Fail, Throw r} a :=
  Db.mark Begin
  match Fail.toResult (() => Throw.toResult body) with
    | Ok (Ok value) =>
      Db.mark Commit
      value
    | Ok (Err refusal) =>
      Db.mark TakeBack
      Throw.throw refusal
    | Err why =>
      Db.mark TakeBack
      Fail.fail why

--| `Sql.onModel`, with the arm for `add`: one of the outcomes a
--| database may give ([`Sql.Add.runAllowed`]), chosen by the way.
def onModel (start: db) (way: Sql.Way) (prog: () → {Db db | e} a): {e} (db, a) :=
  let go: Sql.World db → {e} (db, a) :=
    handle prog() with
      | return result => world => (world.now, result)
      | Db.write write, resume => world =>
        match write.apply world.now with
          | Ok after => resume (Ok ()) { world | now = after }
          | Err clash => resume (Err clash) world
      -- NEW
      | Db.add add, resume => world =>
        match add.run (gapOf world.way) world.now with
          | Ok saved => resume (Ok saved.fst) { world | now = saved.snd }
          | Err clash => resume (Err clash) world
      | Db.mark mark, resume => world => resume () (world.marked mark)
  go { now = start, kept = [], way }

-- A handler for a real database sends `add.steps` (nothing to send means
-- the add was refused before sending, as a write is), reads the one row
-- back with `add.read` (no row: the step's `noRow` clash), then sends
-- `add.rest number`, all in one transaction, and answers the number.
-- `Sql.recording` lists `add.steps`, then `add.rest` of the number the
-- handler outside answered.

--| NEW (`Sql.addOnModel`). An add under the model is the add run with
--| the way's gap: the state it leaves and the number, or the state as it
--| was and the refusal.
theorem addOnModel ∀ (add: Sql.Add db) (way: Sql.Way) (state: db):
    onModel state way (() => save add)
      = match add.run (gapOf way) state with
        | Ok saved => (saved.snd, Ok saved.fst)
        | Err clash => (state, Err clash) :=
  match ran: add.run (gapOf way) state with
    | Ok saved => byComputing
    | Err clash => byComputing

--| So whatever the model answers an add is an answer a database may
--| give: a theorem about every allowed outcome covers a handler run on
--| the model, either way.
theorem addOnModelAllowed ∀ (add: Sql.Add db) (way: Sql.Way) (state: db):
    add.Allows state (add.run (gapOf way) state) :=
  add.runAllowed (gapOf way) state

-- ── A parcel and its first event, both numbered by the database ──────────

type Parcel = { id: Nat, tracking: Text }
type Event = { id: Nat, parcel: Nat, kind: Text }
type Depot = { parcels: List Parcel, events: List Event }

def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Sql.Column Parcel Text :=
  { name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Events.id: Sql.Column Event Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Events.parcel: Sql.Column Event Nat := { name = "parcel", get = .parcel, put = r x => { r | parcel = x } }
def Events.kind: Sql.Column Event Text := { name = "kind", get = .kind, put = r x => { r | kind = x } }

def Depot.eventOf: Sql.Link Depot Event Parcel := {
  table = "events",
  column = Events.parcel.field,
  rows = .events,
  target = "parcels",
  key = Parcels.id.field,
  targetRows = .parcels
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking: Text) => { id, tracking }) |> .with Parcels.id |> .with Parcels.tracking,
  whole = parcel => byComputing,
  key = Parcels.id.unique,
  unique = [Parcels.tracking.unique],
  referredBy = [Depot.eventOf.back],
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Events.table: Sql.Table Depot Event := {
  name = "events",
  shape = Sql.Shape.of ((id parcel: Nat) (kind: Text) => { id, parcel, kind })
    |> .with Events.id
    |> .with Events.parcel
    |> .with Events.kind,
  whole = event => byComputing,
  key = Events.id.unique,
  references = [Depot.eventOf.out],
  rows = .events,
  put = depot rows => { depot | events = rows },
  stored = depot rows => byComputing
}

def Parcels.made: Sql.Made Depot Parcel := Parcels.table.makes Parcels.id
def Events.made: Sql.Made Depot Event := Events.table.makes Events.id

--| Books a parcel and its first event, saved together or not at all:
--| the parcel's number.
def book (tracking: Text): {Db Depot, Fail, Throw Sql.Clash} Nat := transaction (() =>
  match save (Parcels.made.insert (id => { id, tracking })) with
    | Err clash => Throw.throw clash
    | Ok parcel =>
      match save (Events.made.insert (id => { id, parcel, kind = "booked" })) with
        | Err clash => Throw.throw clash
        | Ok _ => parcel)

def depot: Depot := { parcels = [{ id = 1, tracking = "SW1" }], events = [{ id = 4, parcel = 1, kind = "booked" }] }

def booked (way: Sql.Way) (tracking: Text): (Depot, Result (Result Nat Sql.Clash) Text) :=
  onModel depot way (() => Fail.toResult (() => Throw.toResult (() => book tracking)))

test "booked either way: the event has the parcel's number, whatever it is" :=
  let holds := (way: Sql.Way) =>
    match booked way "SW2" with
      | (after, Ok (Ok parcel)) =>
        after.parcels.any (p => p.id == parcel && p.tracking == "SW2")
          && after.events.any (e => e.parcel == parcel && e.id != 4)
      | _ => False
  holds Kept ∧ holds Reversed

test "the two ways make different numbers" := (booked Kept "SW2").snd != (booked Reversed "SW2").snd

test "a code in use: refused, and the depot as it was, either way" :=
  booked Kept "SW1" == (depot, Ok (Err (Taken "parcels")))
    ∧ booked Reversed "SW1" == (depot, Ok (Err (Taken "parcels")))
