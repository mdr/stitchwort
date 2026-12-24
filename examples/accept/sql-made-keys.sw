-- A parcel's number is made by the database, not given by the caller
-- (docs/proposals/sql-library.md, "A key the database makes"). Booking
-- adds a parcel and its first status in one write; the status uses the
-- number the parcel was given. What the database promises of the number
-- is only that no parcel has it, so the model run two ways gives two
-- numbers, and the theorems are about every number it may be.

import Std (Bool, Eq, Exists, List, Nat, Result, Sql, Text, Void)
import Std.Sql.Clash (Taken)

type Parcel = { id: Nat, tracking: Text, owner: Text, delivered: Bool }
type Status = { parcel: Nat, kind: Text }
type Depot = { parcels: List Parcel, statuses: List Status }

def Parcels.id: Sql.Column Parcel Nat := { name = "id", get = .id, put = r x => { r | id = x } }
def Parcels.tracking: Sql.Column Parcel Text :=
  { name = "tracking", get = .tracking, put = r x => { r | tracking = x } }
def Parcels.owner: Sql.Column Parcel Text := { name = "owner", get = .owner, put = r x => { r | owner = x } }
def Parcels.delivered: Sql.Column Parcel Bool :=
  { name = "delivered", get = .delivered, put = r x => { r | delivered = x } }
def Statuses.parcel: Sql.Column Status Nat := { name = "parcel", get = .parcel, put = r x => { r | parcel = x } }
def Statuses.kind: Sql.Column Status Text := { name = "kind", get = .kind, put = r x => { r | kind = x } }

def Depot.statusOf: Sql.Link Depot Status Parcel := {
  table = "statuses",
  column = Statuses.parcel.field,
  rows = .statuses,
  target = "parcels",
  key = Parcels.id.field,
  targetRows = .parcels
}

def Parcels.table: Sql.Table Depot Parcel := {
  name = "parcels",
  shape = Sql.Shape.of ((id: Nat) (tracking owner: Text) (delivered: Bool) => { id, tracking, owner, delivered })
    |> .with Parcels.id
    |> .with Parcels.tracking
    |> .with Parcels.owner
    |> .with Parcels.delivered,
  whole = parcel => byComputing,
  key = Parcels.id.unique,
  unique = [Parcels.tracking.unique],
  referredBy = [Depot.statusOf.back],
  made = Some Parcels.id,
  rows = .parcels,
  put = depot rows => { depot | parcels = rows },
  stored = depot rows => byComputing
}

def Statuses.table: Sql.Table Depot Status := {
  name = "statuses",
  shape = Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .with Statuses.parcel |> .with Statuses.kind,
  whole = status => byComputing,
  key = Statuses.parcel.unique,
  references = [Depot.statusOf.out],
  rows = .statuses,
  put = depot rows => { depot | statuses = rows },
  stored = depot rows => byComputing
}

--| The parcels with their made column, for the laws to name: the table
--| itself declares `id` as made by the database, `id bigint generated
--| always as identity primary key`.
def Parcels.made: Sql.Made Depot Parcel := Parcels.table.makes Parcels.id

--| A parcel as it is booked, whatever number it gets.
def Parcel.booked (tracking owner: Text) (id: Nat): Parcel := { id, tracking, owner, delivered = False }

--| Books a parcel: the parcel, and its first status under the number the
--| database gave the parcel, saved together or not at all.
def book (tracking owner: Text): Sql.Add Depot :=
  Parcels.table.add (Parcel.booked tracking owner)
    |> .then (parcel => Statuses.table.insert { parcel, kind = "booked" })

def depot: Depot := {
  parcels = [{ id = 1, tracking = "SW1", owner = "ada", delivered = True }],
  statuses = [{ parcel = 1, kind = "delivered" }]
}

test "what booking sends: the parcel without its number, then the status with it" :=
  (book "SW2" "bob").steps.map (.statement.text)
    == ["insert into \"parcels\" (\"tracking\", \"owner\", \"delivered\") values ($1, $2, $3) on conflict do nothing returning \"id\""]
    ∧ ((book "SW2" "bob").rest 9).map (.statement)
      == [
        {
          text = "insert into \"statuses\" (\"parcel\", \"kind\") values ($1, $2) on conflict do nothing returning \"parcel\"",
          values = [Sql.Value.Whole 9, Sql.Value.Words "booked"]
        }
      ]

test "booked on the model: the status has the parcel's number, whichever it is" :=
  let check := (gap: Nat) =>
    match (book "SW2" "bob").run gap depot with
      | Err _ => False
      | Ok (parcel, after) =>
        after.parcels.any (p => p.id == parcel && p.tracking == "SW2")
          && after.statuses.any (s => s.parcel == parcel && s.kind == "booked")
          && parcel != 1
  check 0 ∧ check 1

test "the two runs make different numbers: a test that names one passes only one way" :=
  ((book "SW2" "bob").run 0 depot).map (.fst) != ((book "SW2" "bob").run 1 depot).map (.fst)

test "a code in use: refused, whichever number would have been made" :=
  (book "SW1" "bob").run 0 depot == Err (Taken "parcels") ∧ (book "SW1" "bob").run 1 depot == Err (Taken "parcels")

--| The model's own outcome is one a database may give, so what is proved
--| of every allowed outcome is true of every test above.
theorem bookRunsAllowed ∀ (tracking owner: Text) (gap: Nat) (state: Depot):
    (book tracking owner).Allows state ((book tracking owner).run gap state) :=
  (book tracking owner).runAllowed gap state

--| The number booking answers is no earlier parcel's, whatever the
--| database chose.
theorem bookedIsNew ∀ (state after: Depot) (tracking owner: Text) (parcel: Nat)
    (booked: (book tracking owner).Allows state (Ok (parcel, after))) (p: Parcel)
    (earlier: p ∈ state.parcels):
    p.id ≠ parcel :=
  let status := (key: Nat) => Statuses.table.insert { parcel = key, kind = "booked" }
  match Sql.Add.thenSaved (Parcels.made.insert (Parcel.booked tracking owner)) status state after parcel booked with
    | Witness middle (Both added _) =>
      Parcels.made.insertNew (Parcel.booked tracking owner) state middle parcel added p earlier

--| Every delivered parcel has a status. No constraint in a database can
--| say this: it is kept only if every write keeps it.
def Depot.Recorded (depot: Depot): Prop :=
  ∀ (p ∈ depot.parcels) => p.delivered = True → ∃ (s ∈ depot.statuses) => s.parcel = p.id

--| Booking keeps it, whichever number the database makes: the parcels
--| afterwards are the new one, which isn't delivered, and the old ones,
--| whose statuses are all still there.
theorem bookRecorded ∀ (state after: Depot) (tracking owner: Text) (parcel: Nat)
    (before: state.Recorded) (booked: (book tracking owner).Allows state (Ok (parcel, after))):
    after.Recorded :=
  let new := Parcel.booked tracking owner
  let status := (key: Nat) => Statuses.table.insert { parcel = key, kind = "booked" }
  match Sql.Add.thenSaved (Parcels.made.insert new) status state after parcel booked with
    | Witness middle (Both added noted) =>
      let parcels := Parcels.made.insertRows new state middle parcel added
      let kept := Parcels.made.insertKeeps new state middle parcel (.statuses) (rows => byComputing) added
      let statuses := Statuses.table.insertRows middle after _ noted
      let same := Statuses.table.insertKeeps middle after _ (.parcels) (rows => byComputing) noted
      p member wasDelivered =>
        match (rewrite same, parcels at member then member) with
          | Inl isNew => Void.impossible (Bool.falseNotTrue (rewrite <- isNew at wasDelivered then wasDelivered))
          | Inr old =>
            match before p old wasDelivered with
              | (s, sMember, its) => (s, rewrite statuses, kept then Inr sMember, its)
