-- expect-error: E-TYPE-MISMATCH
-- A new row with a wrong value in one column, against the row the proof
-- says is added: the message names the column, in a table of two or of
-- twenty (SW-8425).
import Std (Bool, List, Nat, Sql)

@[sql]
type Job = { id: Nat, done: Bool, after: Nat }
type Shop = { jobs: List Job }
def Jobs.table: Sql.Table Shop Job := Sql.table .jobs (key := .id) |> .withMade .id
def newJob (after: Nat) (other: Job): Sql.Add Shop := Jobs.table.add (id => { id, done = False, after })
def meant (other: Job) (id: Nat): Job := { id, done = False, after = other.id }

theorem added ∀ (shop left: Shop) (after: Nat) (others: List Job) (keys: List Nat)
    (allowed: Sql.Add.AllowsAll (others.map (newJob after)) shop (Ok (keys, left))):
    Sql.Add.AllowsAll (others.map (other => Jobs.table.add (meant other))) shop (Ok (keys, left)) :=
  allowed

@[sql]
type Wide = {
  id: Nat,
  a00: Nat,
  a01: Nat,
  a02: Nat,
  a03: Nat,
  a04: Nat,
  a05: Nat,
  a06: Nat,
  a07: Nat,
  a08: Nat,
  a09: Nat,
  a10: Nat,
  a11: Nat,
  a12: Nat,
  a13: Nat,
  a14: Nat,
  a15: Nat,
  a16: Nat,
  a17: Nat,
  a18: Nat,
  a19: Nat
}

type Hall = { wide: List Wide }

def Wide.table: Sql.Table Hall Wide := Sql.table .wide (key := .id) |> .withMade .id

def wideMade (x id: Nat): Wide := {
  id,
  a00 = x,
  a01 = x,
  a02 = x,
  a03 = x,
  a04 = x,
  a05 = x,
  a06 = x,
  a07 = x,
  a08 = x,
  a09 = x,
  a10 = x,
  a11 = x,
  a12 = x,
  a13 = id,
  a14 = x,
  a15 = x,
  a16 = x,
  a17 = x,
  a18 = x,
  a19 = x
}

def wideMeant (x id: Nat): Wide := {
  id,
  a00 = x,
  a01 = x,
  a02 = x,
  a03 = x,
  a04 = x,
  a05 = x,
  a06 = x,
  a07 = x,
  a08 = x,
  a09 = x,
  a10 = x,
  a11 = x,
  a12 = x,
  a13 = x,
  a14 = x,
  a15 = x,
  a16 = x,
  a17 = x,
  a18 = x,
  a19 = x
}

theorem wideRow ∀ (hall left: Hall) (x: Nat) (keys: List Nat)
    (added: Sql.Add.AllowsAll [Wide.table.add (wideMade x)] hall (Ok (keys, left))):
    Sql.Add.AllowsAll [Wide.table.add (wideMeant x)] hall (Ok (keys, left)) :=
  added
