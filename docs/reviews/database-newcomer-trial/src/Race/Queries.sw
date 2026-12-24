-- What the service asks of its database, and what it changes.
namespace Race
import Std (Bool, Instant, Nat, Option, Sql, Text)

def runnerById (id: Nat): Sql.Query Event Runner := Runners.table.all |> .whereIs (.id) id

--| The runners still in the race, by bib; of one club, or of all.
def entered (club: Option Nat): Sql.Ordered Event Runner Runner :=
  let running := Runners.table.all |> .whereIs (.withdrawn) False
  let chosen := match club with
    | Some id => running.whereIs (.club) (Some id)
    | None => running
  chosen.orderBy (.bib)

def finishOf (runner: Nat): Sql.Query Event Finish := Finishes.table.all |> .whereIs (.runner) runner

--| A line of the results.
@[json]
type Placed = {
  @[json.digits] bib: Nat,
  name: Text,
  @[json.digits] seconds: Nat,
  crossed: Instant
}

--| Everyone who finished, the fastest first.
def results: Sql.Ordered Event (Sql.Joined Finish Runner) Placed :=
  Finishes.table.all.join Runners.table.all Event.finishOf.toTarget
    |> .ordered (Sql.ofLeft (.seconds)).ascending
    |> .thenBy (Sql.ofRight (.bib)).ascending
    |> .select
      (Sql.Choice.of (bib name seconds crossed => { bib, name, seconds, crossed })
        |> .with (Sql.ofRight (.bib))
        |> .with (Sql.ofRight (.name))
        |> .with (Sql.ofLeft (.seconds))
        |> .with (Sql.ofLeft (.crossed)))

--| How many runners each club entered, by the club's number; `None`, which
--| comes last, is those of no club.
def perClub: Sql.Ordered Event (Sql.Group (Option Nat) Nat) (Sql.Group (Option Nat) Nat) :=
  Runners.table.all.groupBy (Sql.the (.club)) Sql.count |> .ordered Sql.byKey.ascending

def enter (bib: Nat) (name: Text) (club: Option Nat) (category: Text): Sql.Add Event :=
  Runners.table.add (id => { id, bib, name, club, withdrawn = False, category })

def found (name: Text): Sql.Add Event := Clubs.table.add (id => { id, name })

def record (runner seconds: Nat) (crossed: Instant): Sql.Write Event :=
  Finishes.table.insert { runner, seconds, crossed }

def withdraw (runner: Nat): Sql.Write Event := Runners.table.set [Sql.to (.withdrawn) True] (.id) (Sql.is runner)

def remove (runner: Nat): Sql.Write Event := Runners.table.delete (.id) (Sql.is runner)
