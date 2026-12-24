-- Writes that must find a row: `deleteExisting` and its likes are refused with
-- `NoSuchRow` when they match none, so a handler answers 404 with no read
-- before the write and no transaction round it. A plain `delete` of no row is
-- saved, having done nothing. The guide's chapter 14 uses `setExisting`.
import Std (Fail, List, Nat, Option, Result, Sql, Text)
import Std.Sql.Clash (NoSuchRow, StillUsed)
import Std.Sql.Way (Kept)

type Runner = { id: Nat, name: Text }
type Finish = { runner: Nat, seconds: Nat }
type Race = { runners: List Runner, finishes: List Finish }

def Race.finishOf: Sql.Link Race Finish Runner := Sql.link "finishes" (.finishes) (.runner) "runners" (.runners) (.id)

def Runners.table: Sql.Table Race Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name))
    (whole := runner => byComputing)
    (key := (.id))
    |> .withReferrer Race.finishOf

--| What a request is answered.
type Answer = | Done | NotFound | Refused

--| Takes a runner out of the race, who must be in it and not in the results.
def remove (id: Nat): Sql.Write Race := Runners.table.deleteExisting (.id) (Sql.is id)

def removed (id: Nat): {Sql Race, Fail} Answer := match (remove id).save with
  | Ok _ => Done
  | Err (NoSuchRow _) => NotFound
  | Err _ => Refused

def race: Race :=
  { runners = [{ id = 1, name = "ada" }, { id = 2, name = "bob" }], finishes = [{ runner = 1, seconds = 900 }] }

test "removed once, then there is no such runner; one in the results stays" :=
  Sql.onModel race Kept (() => Fail.toResult (() => (removed 2, removed 2, removed 1)))
    == ({ race | runners = [{ id = 1, name = "ada" }] }, Ok (Done, NotFound, Refused))

test "a plain delete of no row is saved" := (Runners.table.delete (.id) (Sql.is 9)).apply race == Ok race

test "it is one statement and what it asks first, the last refused when it changes no row" :=
  (remove 2).steps.map (step => (step.statement.text, step.atRows, step.noChange))
    == [
      (
        "select 1 from \"finishes\" where \"runner\" in (select \"id\" from \"runners\" where (\"id\" = $1)) limit $2",
        Some (1, StillUsed "runners" "finishes" "runner"),
        None
      ),
      ("delete from \"runners\" where \"id\" = $1", None, Some (NoSuchRow "runners"))
    ]

--| Somebody other than the runner removed is still in the race: a saved
--| `deleteExisting` is a saved delete, whose laws serve.
theorem othersStay ∀ (before after: Race) (id: Nat)
    (saved: (remove id).apply before = Ok after) (runner: Runner)
    (there: runner ∈ before.runners)
    (other: ((Sql.is id).on (.id)).holds runner = False):
    runner ∈ after.runners :=
  let plain := (Runners.table.deleteExistingSaved before after ((Sql.is id).on (.id)) saved).left
  (Runners.table.deleteRow before after ((Sql.is id).on (.id)) plain runner).backward (Both there other)

--| `NotFound` is answered only when nobody has the number.
theorem notFoundIsTrue ∀ (state: Race) (id: Nat)
    (answered: (Sql.onModel state Kept (() => Fail.toResult (() => removed id))).snd = Ok NotFound):
    state.runners.any ((Sql.is id).on (.id)).holds = False :=
  match did: (remove id).apply state with
    | Err (NoSuchRow name) => Runners.table.deleteExistingRefused state ((Sql.is id).on (.id)) name did
