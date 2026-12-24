-- The race's records, the model of its database, and its tables.
namespace Race
import Std (Instant, List, Nat, Option, Sql, Text)

--| A running club. The database numbers the clubs.
type Club = { id: Nat, name: Text }

--| Someone entered for the race, in a category such as `open`. `club` is `None` for a runner of no club.
type Runner = {
  id: Nat,
  bib: Nat,
  name: Text,
  club: Option Nat,
  withdrawn: Bool,
  category: Text
}

--| A runner's arrival: the time taken, in seconds, and when they crossed the line.
type Finish = { runner: Nat, seconds: Nat, crossed: Instant }

--| Everything the race's database holds: the model of it.
type Event = { clubs: List Club, runners: List Runner, finishes: List Finish }

--| A runner may be of a club: `runners.club` refers to `clubs.id`.
def Event.clubOf: Sql.Link Event Runner Club := Sql.link "runners" (.runners) (.club) "clubs" (.clubs) (.id)

--| A finish is a runner's: `finishes.runner` refers to `runners.id`.
def Event.finishOf: Sql.Link Event Finish Runner := Sql.link "finishes" (.finishes) (.runner) "runners" (.runners) (.id)

def Clubs.table: Sql.Table Event Club :=
  Sql.table "clubs"
    (.clubs)
    (Sql.Shape.of ((id: Nat) (name: Text) => { id, name }) |> .with (.id) |> .with (.name))
    (whole := club => byComputing)
    (key := (.id))
    |> .withMade (.id)
    |> .withUnique (.name)
    |> .withReferrer Event.clubOf

def Runners.table: Sql.Table Event Runner :=
  Sql.table "runners"
    (.runners)
    (Sql.Shape.of ((id bib: Nat) (name: Text) (club: Option Nat) (withdrawn: Bool) (category: Text) =>
      { id, bib, name, club, withdrawn, category })
      |> .with (.id)
      |> .with (.bib)
      |> .with (.name)
      |> .with (.club)
      |> .with (.withdrawn)
      |> .with (.category))
    (whole := runner => byComputing)
    (key := (.id))
    |> .withMade (.id)
    |> .withUnique (.bib)
    |> .withReference Event.clubOf
    |> .withReferrer Event.finishOf

def Finishes.table: Sql.Table Event Finish :=
  Sql.table "finishes"
    (.finishes)
    (Sql.Shape.of ((runner seconds: Nat) (crossed: Instant) => { runner, seconds, crossed })
      |> .with (.runner)
      |> .with (.seconds)
      |> .with (.crossed))
    (whole := finish => byComputing)
    (key := (.runner))
    |> .withReference Event.finishOf
